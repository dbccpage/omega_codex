import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.BezoutShortIntegers

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

variable {I : Index} {X : Primes} {Q w t ε ε' : I.K}

theorem Index.K.Large.div_pow_le (h : Q.Large) (C : ℕ) {a b c : ℕ} (lt : a + c < b) : C * Q ^ a / Q ^ b ≤ 1 / Q ^ c := by
  have := h.pos
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_assoc, ← pow_add]
  exact h.mul_pow_le C lt

def Pretheory.Stable (T : Pretheory I X) (K : T.gen.Noise (int I)) (w t ε : I.K) : Prop :=
  ∀ (N : I.Z) (s), N.size ≤ s → s ≤ t → T.rk.gap (N • (T.gen.β (w - s) ⊓ K)) K ≤ ε

namespace Pretheory.Stable
variable {T : Theory I X} {K : T.gen.Noise (int I)}

theorem mono (h : T.Stable K w t ε) (le : ε ≤ ε') : T.Stable K w t ε' := fun N s a b => (h N s a b).trans le

protected theorem iInf {K : I.N → T.gen.Noise (int I)} (n : I.N) (h : ∀ j, T.Stable (K j) w t ε) (hK : Internal K) :
    T.Stable ((T.gen.β w).iInf n K) w t (n.val * ε) := fun N s a b => by
  refine (T.rk.gap_iInf_le n K _ _).trans ?_
  rw [T.rk.gap_of_le ((Noise.smul_mono inf_le_left).trans (smul_β_le (by linarith))), zero_add]
  exact n.sum_le fun j hj => (T.rk.gap_mono (Noise.smul_mono (inf_le_inf_left _ (Noise.iInf_le K hj))) le_rfl).trans (h j N s a b)

theorem gap_top (h : T.Stable K w t ε) (hw : t ≤ w) {b q : I.K} (hb : 0 ≤ b) (hq : 0 < q) (le : (q + 1) * b ≤ t) :
    T.rk.gap (T.gen.β w) (T.gen.β (w - b) ⊔ K) ≤ T.rk.gap (T.gen.β w) K / q + ε := by
  obtain ⟨j, hj, k⟩ := q.ceil.exists_small_fall (fun j => T.rk.gap (T.gen.β (w - j.val * b)) K) (Index.K.ceil_pos hq)
  have room : j.val * b + b ≤ t := by nlinarith [Index.N.val_add_one_le hj, Index.K.ceil_lt_add_one hq.le]
  obtain ⟨v, ne, hv⟩ := Z.exists_size (mul_nonneg j.val_nonneg hb)
  simp only [Index.N.val_zero, zero_mul, sub_zero, Index.N.val_add, Index.N.val_one] at k
  set B := T.gen.β (w - j.val * b)
  set B' := T.gen.β (w - (j.val + 1) * b)
  have sub : B' ≤ B := β_mono (by linarith)
  have e : T.rk.gap B K - T.rk.gap B' K = T.rk.gap B (B' ⊔ B ⊓ K) := by
    have := T.rk.gap_sup B B' K
    rw [sup_eq_left.2 sub] at this
    rw [inf_comm, ← sup_inf_assoc_of_le _ sub, inf_comm, Rank.gap_inf]
    simp [this]
  have a := T.rk.gap_mono (T.gen.β_le_smul_sup (w := w) (w' := w - j.val * b) (t := w - b) ne (by linarith) (by linarith))
    (le_refl (T.gen.β (w - b) ⊔ K)) |>.trans (T.rk.gap_sup_le ..)
  rw [T.rk.gap_of_le (Y := T.gen.β (w - b)) le_sup_left, add_zero] at a
  refine a.trans ((T.rk.gap_triangle _ (v • (B' ⊔ B ⊓ K)) _).trans (add_le_add ((T.rk.gap_smul_le ..).trans ?_) ?_))
  · rw [le_div_iff₀ hq]
    rw [e] at k
    nlinarith [q.le_ceil, T.rk.gap_nonneg B (B' ⊔ B ⊓ K), T.rk.gap_nonneg (T.gen.β (w - q.ceil.val * b)) K]
  · rw [Noise.smul_sup]
    refine (T.rk.gap_sup_sup ..).trans ?_
    rw [T.rk.gap_of_le (smul_β_le (by linarith)), zero_add]
    exact h v _ hv.le (by linarith)

end Pretheory.Stable

namespace Theory
variable (T : Theory I X) {D : Div I X} {u₀ u : I.K}

theorem h1_sub_le_half {H : I.K} (h : D.Below (w / 2)) (ht : 0 ≤ t) (le : t ≤ w / 2) (hH : T.h1 D.B (w / 2) u ≤ H) :
    T.h1 D.B (w - t) u - T.h1 D.B w u ≤ 2 * t * H / w := by
  rw [le_div_iff₀ (by linarith [h.pos])]
  linarith [T.h1_sub_le (w := w - t) (w' := w) h (by linarith) (by linarith) u, mul_le_mul_of_nonneg_left hH ht]

theorem corank_le_sq (h : D.Below Q) (hw : Q ≤ w) (hu : Q⁻¹ ≤ u) (ξ) : T.corank D.B w ξ u ≤ Q ^ 2 := by
  rw [sq, ← inv_mul_le_iff₀ h.pos]
  linarith [T.h1_add_corank_le h hw ξ u, T.h1_nonneg D.B w u, mul_le_mul_of_nonneg_right hu (T.corank_nonneg D.B w ξ u)]

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Index.K.Large.log_le_quarter {a x : I.K} (hQ : Q.Large) (hw : Q ^ 100 ≤ w) (many : w.log ≤ 4 * x) (pos : 0 < a)
    (le : a ≤ 8 * Q) : a.log ≤ x := by
  have := K.log_le_log (pow_pos pos 4) (b := w) <| (pow_le_pow_left₀ pos.le le 4).trans <|
    le_trans (by push_cast; linarith) ((hQ.mul_pow_le 4096 (by norm_num : 4 < 100)).trans hw)
  rw [K.log_pow pos] at this
  push_cast at this
  linarith

theorem exists_stable (hQ : Q.Large) (h : D.Below Q) (hw : Q ^ 100 ≤ w) (many : w.log ≤ 4 * D.s.logCard) (hu : Q⁻¹ ≤ u₀) :
    ∃ u ∈ Set.Ioo u₀ (u₀ + Q⁻¹), ∀ ξ, T.Stable (T.piece D.B w ξ u) w (Q ^ 20) (1 / Q ^ 10) := by
  have pos := hQ.pos
  have wide {n} (lt : n < 100) : Q ^ n ≤ w / 2 := by have := hQ.mul_pow_le 2 lt; push_cast at this; linarith
  have half : Q ≤ w / 2 := by simpa using wide (n := 1) (by norm_num)
  obtain ⟨g, eg⟩ : ∃ g, g = 1 / Q ^ 20 := ⟨_, rfl⟩
  have hg : 0 < g := by rw [eg]; positivity
  obtain ⟨u, lo, hi, reg⟩ := T.exists_regular D.B (u := u₀) (u' := u₀ + Q⁻¹) (g := 2 * g) w 0 (by positivity)
    (by have := hQ.div_pow_le 8 (by norm_num : 0 + 1 < 20); rw [eg]; push_cast at this; linear_combination this)
  refine ⟨u, ⟨by linarith, by linarith⟩, fun ξ N s hN hs => ?_⟩
  have s₀ := N.size_nonneg.trans hN
  have s₁ := hs.trans (wide (by norm_num))
  have hu' : Q⁻¹ ≤ u := by linarith
  have u_pos := (inv_pos.2 pos).trans_le hu'
  have Z {v} (le : Q⁻¹ ≤ v) : T.h1 D.B (w - s) v - T.h1 D.B w v ≤ 2 * Q ^ 20 * Q ^ 2 / Q ^ 100 :=
    (T.h1_sub_le_half (h.mono half) s₀ s₁ ((T.h1_le_corank D _ 0 ((inv_pos.2 pos).le.trans le)).trans
      (T.corank_le_sq h half le 0))).trans (by gcongr)
  have top : T.rk.gap (T.gen.β w) (T.gen.β (w - s) ⊔ T.piece D.B w ξ u) ≤ 2 * Q ^ 20 * Q ^ 2 / Q ^ 100 * (2 / Q⁻¹) := by
    have := T.bezout (N := 1) (w := w - s) (w' := w) (h.mono (by linarith)) one_ne_zero (by simpa) u_pos
      (hQ.log_le_quarter hw many (by positivity) ((div_le_div_of_nonneg_left (by norm_num) (inv_pos.2 pos) hu').trans
        (by rw [div_inv_eq_mul]; linarith))) ξ
    rw [one_smul] at this
    exact this.trans (by gcongr; exact Z hu')
  have narrow : T.corank D.B (w - s) ξ (u - g) - T.corank D.B w ξ (u - 2 * g) ≤ 2 * Q ^ 20 * Q ^ 2 / Q ^ 100 / g := by
    rw [le_div_iff₀ hg]
    linarith [T.h1_convex D.B (w - s) ξ (u - g) (u - 2 * g), T.h1_convex D.B w ξ (u - 2 * g) (u - g), Z (v := u - 2 * g) (by linarith),
      T.h1_anti_width (w := w - s) (w' := w) (u := u - g) (h.mono (by linarith)) (by linarith) (by linarith [inv_pos.2 pos])]
  have level : T.corank D.B w ξ (u - 2 * g) - T.corank D.B w ξ u ≤ 8 * (2 * g) / Q⁻¹ * Q ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((sub_le_self _ (T.corank_nonneg D.B w 0 (u₀ + Q⁻¹))).trans
      (T.corank_le_sq (w := w) h (by linarith) hu 0)) (by positivity))
    have := reg ξ ξ u (by linarith) _ le_rfl
    rw [add_sub_cancel_left] at this
    unfold Pretheory.corank at this ⊢
    linarith
  have e₁ := T.rk.gap_sup (T.gen.β w) (T.gen.β (w - s)) (T.piece D.B w ξ u)
  rw [sup_eq_left.2 (β_mono (by linarith)), T.gap_piece] at e₁
  have e₂ := T.rk.gap_inf (T.gen.β (w - s)) (T.piece D.B w ξ u) (T.piece D.B (w - s) ξ (u - g))
  rw [inf_eq_right.2 (T.piece_mono D.B ξ (by linarith) (by linarith)), T.gap_piece] at e₂
  refine ((T.rk.gap_mono le_rfl (T.smul_piece_le D.B (t := w - s) (u := u - g) (N := N) ξ (by linarith) (by linarith))).trans
    (T.rk.gap_smul_le ..)).trans ?_
  have a := hQ.div_pow_le 12 (by norm_num : 23 + 10 < 100)
  have b := hQ.div_pow_le 6 (by norm_num : 42 + 10 < 100)
  have c := hQ.div_pow_le 48 (by norm_num : 3 + 10 < 20)
  subst eg
  simp only [one_div, div_inv_eq_mul, Nat.cast_ofNat] at *
  linear_combination top + narrow + level + e₁ - e₂ + (a + b + c) / 3

end Theory
end FiniteCoverTheory.DivisibilityMarkings
