import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SeriesFactorization.PolynomialRoot
noncomputable section
open Classical Filter Polynomial
namespace PadicSections.G.LocalCurveModels

section W2
variable {S : Type} [NormedField S] [IsUltrametricDist S] [IsAlgClosed S]

theorem exists_root_norm_lt_norm (p : S[X]) {c : S} (hc : c ≠ 0) (h : ∃ n, ‖p.coeff 0‖ < ‖p.coeff n‖ * ‖c‖ ^ n) :
    ∃ z, p.IsRoot z ∧ ‖z‖ < ‖c‖ := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨β, hβ, hβ1⟩ := exists_root_norm_lt_one (p.comp (C c * X)) ⟨n, by
    rw [comp_C_mul_X_coeff, comp_C_mul_X_coeff, pow_zero, mul_one, norm_mul, norm_pow]; exact hn⟩
  refine ⟨c * β, ?_, ?_⟩
  · have := hβ; rw [IsRoot.def, eval_comp] at this; simpa using this
  · rw [norm_mul]; exact mul_lt_of_lt_one_right (norm_pos_iff.2 hc) hβ1

theorem norm_taylor_coeff_eq_one (p : S[X]) (e : ℕ) (hp : ∀ n, ‖p.coeff n‖ ≤ 1) (he : ‖p.coeff e‖ = 1) {w : S} (hw : ‖w‖ < 1) :
    ‖(taylor w p).coeff e‖ = 1 := by
  rw [taylor_coeff, eval_eq_sum_range, Finset.sum_range_succ', hasseDeriv_coeff, pow_zero, mul_one, zero_add,
    Nat.choose_self, Nat.cast_one, one_mul]
  have hr : ‖∑ i ∈ Finset.range (hasseDeriv e p).natDegree, (hasseDeriv e p).coeff (i + 1) * w ^ (i + 1)‖ ≤ ‖w‖ := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
    rw [hasseDeriv_coeff, norm_mul, norm_mul, norm_pow, pow_succ]
    have h1 : ‖((i + 1 + e).choose e : S)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one S _
    have h2 : ‖w‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) hw.le
    calc ‖((i + 1 + e).choose e : S)‖ * ‖p.coeff (i + 1 + e)‖ * (‖w‖ ^ i * ‖w‖) ≤ 1 * 1 * (1 * ‖w‖) := by
          gcongr
          · exact hp _
      _ = ‖w‖ := by ring
  have hlt := lt_of_le_of_lt hr hw
  rw [add_comm, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [he]; exact hlt.ne'), he]
  first | exact max_eq_left hlt.le | exact max_eq_right hlt.le | simp [hlt.le]

theorem exists_root_near_of_norm_eval_lt_one (p : S[X]) (e : ℕ) (he0 : 0 < e) (hp : ∀ n, ‖p.coeff n‖ ≤ 1) (he : ‖p.coeff e‖ = 1) {w : S}
    (hw : ‖w‖ < 1) (hv : ‖p.eval w‖ < 1) : ∃ w', p.IsRoot w' ∧ ‖w' - w‖ ^ (2 * e) ≤ ‖p.eval w‖ := by
  by_cases h0 : p.eval w = 0
  · exact ⟨w, h0, by rw [sub_self, norm_zero, zero_pow (by omega)]; exact norm_nonneg _⟩
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (p.eval w) (by omega : 0 < 2 * e)
  have hc0 : c ≠ 0 := fun h => h0 (by rw [← hc, h, zero_pow (by omega)])
  have hcn : ‖c‖ ^ (2 * e) = ‖p.eval w‖ := by rw [← norm_pow, hc]
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hc1 : ‖c‖ < 1 := by
    by_contra h; push Not at h
    have : 1 ≤ ‖c‖ ^ (2 * e) := one_le_pow₀ h
    rw [hcn] at this; exact absurd hv (not_lt.2 this)
  obtain ⟨β, hβ, hβc⟩ := exists_root_norm_lt_norm (taylor w p) hc0 ⟨e, by
    rw [taylor_coeff_zero, norm_taylor_coeff_eq_one p e hp he hw, one_mul, ← hcn]
    exact pow_lt_pow_right_of_lt_one₀ hcpos hc1 (by omega)⟩
  refine ⟨β + w, ?_, ?_⟩
  · have := hβ; rw [IsRoot.def, taylor_eval] at this; exact this
  · rw [add_sub_cancel_right, ← hcn]
    exact pow_le_pow_left₀ (norm_nonneg _) hβc.le _
end W2
end PadicSections.G.LocalCurveModels
