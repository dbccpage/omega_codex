import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Poles.GoodPlaces
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.GaussianPlanarChains

namespace FormsAsCovers.Infinity.True.Base

open Grand NumberField FormsAsCovers.Graph Patch Pole Real
open FormsAsCovers.Tube (view)
open Polar (HasLabel)
open FormsAsCovers.Boundary.Leaf (IsWeak isWeak_iff isWeak_smul)

variable {n k : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {p : Pair n} {K : Complexify n k} {K' : Complexify (base n) 1} {x : Point k} {q : Point 1} {ε : ℝ}

omit [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem zp_det_eq_zp_chain (p : Pair n) (N : ℕ) [NeZero N] : p.det.zp N = p.chain.zp N := by
  have := (p.det.fieldAnomaly_rat (k := N) (Rat.cast_natCast N).symm).symm.trans ((p.first (.mk0 N (NeZero.ne _))).trans (p.chain.fieldAnomaly_rat (k := N) (by simp)))
  simp [Chain.zp, this]

theorem legs_pos {κ} (h : HasLabel K (view p.chain 1) κ x) : 0 < p.chain.z ∧ 0 < p.chain.mirror.z := by
  obtain ⟨b, h, -⟩ := h
  simpa only [Tube.view_z, view_one_mirror_z] using And.intro h.z_pos (show 0 < (view p.chain 1).mirror.z from h.mirror_z ▸ div_pos h.z_pos (sqrt_pos.2 h.det_pos))

variable [NeZero n]

theorem moduli {κ κ'} (m : p ∈ good n ε) (h : HasLabel K (view p.chain 1) κ x) (ne : detAt x ≠ 0) (small : ‖yAt x‖ ≤ ε) (h' : HasLabel K' (view p.det 1) κ' q) :
    ‖q.1 0 0‖ = ‖detAt x‖ ∧ ‖q.2.1 0 * q.2.2 0‖ = ‖detAt x * yAt x‖ ∧ yAt x ≠ 0 ∧ p.chain.mirror.z * (‖detAt x‖ ^ 2 * (1 + ‖yAt x‖ ^ 2)) = p.chain.z := by
  have z := legs_pos h
  obtain ⟨b, h, -, r⟩ := h; obtain ⟨b', h', -, r'⟩ := h'
  have e : ‖detSigma x‖ = ‖yAt x‖ * ‖detAt x‖ := by rw [← norm_mul, yAt, div_mul_cancel₀ _ ne]; rfl
  have weak (κ) : IsWeak p.chain κ ↔ ‖yAt x‖ ^ 2 ≤ κ ^ 2 :=
    (isWeak_smul.symm.trans (isWeak_iff r h)).trans (by rw [e, mul_pow, mul_le_mul_iff_left₀ (by positivity)])
  have same (κ) : ‖q.2.1 0 * q.2.2 0‖ ^ 2 ≤ κ ^ 2 * ‖q.1 0 0‖ ^ 2 ↔ ‖yAt x‖ ^ 2 ≤ κ ^ 2 := by
    rw [← weak, ← m.2 ((weak _).2 (by gcongr)), isWeak_smul.symm.trans (isWeak_iff r' h')]; simp [detSigma, detAt, dotProduct, mul_comm]
  obtain ⟨pos, len'⟩ := length_eq h' r'
  have len := r.length h
  simp only [Tube.view_z, view_one_mirror_z, legs_det, ← Complex.sq_norm, e, eq_div_iff z.2.ne'] at len len'
  have le := (same _).2 le_rfl
  have g : ‖q.1 0 0‖ ≠ 0 := fun z => by rw [z] at le; nlinarith
  have ge := (same (‖q.2.1 0 * q.2.2 0‖ / ‖q.1 0 0‖)).1 (by rw [← mul_pow, div_mul_cancel₀ _ g])
  rw [div_pow, le_div_iff₀ (by positivity)] at ge
  have u : ‖q.2.1 0 * q.2.2 0‖ = ‖q.1 0 0‖ * ‖yAt x‖ := (sq_eq_sq₀ (by positivity) (by positivity)).1 (by linarith)
  have d : ‖q.1 0 0‖ = ‖detAt x‖ := (sq_eq_sq₀ (by positivity) (by positivity)).1
    (mul_right_cancel₀ (mul_pos z.2 (show 0 < 1 + ‖yAt x‖ ^ 2 by positivity)).ne' (by rw [u] at len'; linarith))
  exact ⟨d, by rw [u, d, norm_mul], fun z => pos.ne' (by rw [u, z, norm_zero, mul_zero]), by linarith⟩

variable [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2)
include hi two

theorem depth_label {κ} (m : p ∈ good n ε) (h : HasLabel K (view p.chain 1) κ x) (ne : detAt x ≠ 0) (small : ‖yAt x‖ ≤ ε) (one : ‖yAt x‖ ≤ 1) :
    IsQuaternion p.det ∧ ‖yAt x‖ = exp (-(depth p.det / p.det.z)) ∧ spot p.det = -2 * log ‖detAt x‖ := by
  have z := legs_pos h
  obtain ⟨K', points⟩ := exists_base_points hi two
  obtain ⟨b, q, hb, r⟩ := points _ p.det_fixed ((legs_det p).1 ▸ z.1) ((legs_det p).2 ▸ z.2)
  obtain ⟨g, u, y, len⟩ := moduli m h ne small ⟨b, hb, rfl, r⟩
  have d := (depth_eq hb r).1
  rw [Tube.view_z, view, depth_smul, g, u, norm_mul, div_mul_cancel_left₀ (by positivity), max_eq_left ((one_le_inv₀ (by positivity)).2 one), log_inv] at d
  have e : ‖yAt x‖ = exp (-(depth p.det / p.det.z)) := by rw [d, mul_div_cancel_left₀ _ ((legs_det p).1 ▸ z.1.ne'), neg_neg, exp_log (by positivity)]
  refine ⟨(isQuaternion_det hi two z.1 z.2).1, e, ?_⟩
  rw [spot, ← e, (legs_det p).1, (legs_det p).2, ← len, show -2 * log ‖detAt x‖ = log (‖detAt x‖ ^ 2)⁻¹ by simp]
  have := z.2
  congr 1; field_simp

end FormsAsCovers.Infinity.True.Base
