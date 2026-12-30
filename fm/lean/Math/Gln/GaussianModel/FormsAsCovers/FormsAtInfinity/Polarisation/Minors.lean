import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.BasePolarisation

namespace FormsAsCovers.Infinity.Polar

open Filter
open scoped Matrix

variable {n : ℕ} {x : Point n}

theorem within_of_inv {R : ℝ} (le : ‖x‖ ≤ R) (det : detAt x ≠ 0) (inv : ∀ i, n * ‖(Matrix.of x.1)⁻¹ i‖ ≤ R) (dir : 1 ≤ R * ‖x.2.1‖) : Within R x :=
  ⟨le, fun v => (pi_norm_le_iff_of_nonneg (mul_nonneg ((norm_nonneg _).trans le) (norm_nonneg _))).2 fun i => le_of_eq_of_le
    (show _ = ‖((Matrix.of x.1)⁻¹ *ᵥ .of x.1 *ᵥ v) i‖ by simp [Matrix.nonsing_inv_mul (.of x.1) det.isUnit]) ((norm_dot_le ..).trans (by grw [← mul_assoc, inv i])), dir⟩

def MinorsLE (g : Matrix (Fin n) (Fin n) ℂ) (B : ℝ) : Prop := (∀ i k, ‖g i k‖ ≤ B) ∧ ∀ i j k m, ‖g i k * g j m - g i m * g j k‖ ≤ B

structure Distant (H l : ℝ) (x : Point n) : Prop where
  one : 1 ≤ l
  det : detAt x ≠ 0
  y : ‖yAt x‖ ≤ H
  g : MinorsLE (.of x.1) (H * l)
  inv : MinorsLE (Matrix.of x.1)⁻¹ (H * l)
  p_le : ‖x.2.1‖ ≤ H * l
  le_p : l ≤ H * ‖x.2.1‖
  α : ‖x.2.2‖ ≤ H
  π : ‖(Matrix.of x.1)⁻¹ *ᵥ x.2.1‖ ≤ H
  β : l ≤ H * ‖x.2.2 ᵥ* (Matrix.of x.1)⁻¹‖

variable (n) in
theorem exists_natural_of_distant [NeZero n] : ∃ C : ℕ, ∀ H ≥ 2, ∀ l (x : Point n), Distant H l x →
    2 ≤ H ^ C ∧ Within (H ^ C * (1 + ‖x.2.1‖)) x ∧ ∀ i, ‖x.2.1 i‖ = ‖x.2.1‖ → Natural (H ^ C) i x := by
  obtain ⟨C, h₁, h₂⟩ := ((convex_divisor_aux_of_bounded fun H => n * H ^ 3).and (convex_divisor_aux_of_bounded fun H => H + (H ^ 2 * (1 + H) + n ^ 2 * H ^ 3))).exists
  refine ⟨C, fun H H2 l x d => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have H1 : 1 ≤ H := by linarith
  have l1 := d.one
  have b₃ := h₁ H H2
  have b₂ : n * H ^ 2 ≤ H ^ C := le_trans (by gcongr; simp) b₃
  have b₁ : H ^ 2 ≤ H ^ C := (le_mul_of_one_le_left (by positivity) n1).trans b₂
  have b₀ : H ≤ H ^ C := (le_self_pow₀ H1 two_ne_zero).trans b₁
  have pi {v : Vec n} {B} (h : ∀ k, ‖v k‖ ≤ B) : ‖v‖ ≤ B := (pi_norm_le_iff_of_nonempty _).2 h
  have Hl : H * l ≤ H ^ 2 * ‖x.2.1‖ := by grw [d.le_p]; linarith
  have p1 : 1 ≤ H * ‖x.2.1‖ := l1.trans d.le_p
  have p0 : 0 < ‖x.2.1‖ := pos_of_mul_pos_right (one_pos.trans_le p1) (by linarith)
  have big : H * l ≤ H ^ C * (1 + ‖x.2.1‖) := Hl.trans (mul_le_mul b₁ (by simp) p0.le (by positivity))
  refine ⟨H2.trans b₀, within_of_inv (max_le ((pi_norm_le_iff_of_nonempty _).2 fun i => (pi (d.g.1 i)).trans big) (max_le (d.p_le.trans big)
    (d.α.trans ((le_mul_of_one_le_right (by linarith) l1).trans big)))) d.det (fun i => by grw [pi (d.inv.1 i), Hl, ← mul_assoc, b₂]; gcongr; simp)
    (p1.trans (by gcongr; exact (le_mul_of_one_le_right (by linarith) l1).trans big)), fun i top => ?_⟩
  have ne : x.2.1 i ≠ 0 := norm_pos_iff.1 (top ▸ p0)
  obtain ⟨-, det, y, g, inv, -, lp, α, π, β⟩ := d
  have ey := yAt_eq_inv' x
  have e₁ := Matrix.mul_nonsing_inv (.of x.1) det.isUnit; have e₂ := Matrix.nonsing_inv_mul (.of x.1) det.isUnit
  generalize (Matrix.of x.1)⁻¹ = A at *
  have ep (j) : x.1 j ⬝ᵥ A *ᵥ x.2.1 = x.2.1 j := show (.of x.1 *ᵥ A *ᵥ x.2.1) j = _ by simp [e₁]
  refine ⟨top, (pi (g.1 i)).trans (by grw [Hl, b₁]), fun j => pi fun k => le_of_mul_le_mul_right ?_ p0, α.trans b₀, ?_, fun t B a b c => ?_⟩
  · rw [← top, ← norm_mul, show _ * x.2.1 i = (x.1 j k • x.1 i - x.1 i k • x.1 j) ⬝ᵥ A *ᵥ x.2.1 by simp [ep]; field_simp, top]
    grw [norm_dot_le, π, pi (B := H * l) fun m => le_of_eq_of_le (by simp [mul_comm]) (g.2 j i k m), Hl, ← b₃]; linarith
  · have := β.trans (mul_le_mul_of_nonneg_left (pi fun k => (norm_dot_le ..).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pi (inv.1 · k)) (norm_nonneg x.2.2)) n.cast_nonneg)) (by linarith))
    grw [← b₂]; exact le_of_mul_le_mul_right (a := l) (by linarith) (by linarith)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = x.1 i ⬝ᵥ t / x.2.1 i := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = .of x.1 *ᵥ t - θ • x.2.1 := ⟨_, rfl⟩
  have B0 := (norm_nonneg _).trans a
  have θB : ‖θ‖ ≤ B := by rwa [hθ, norm_div, top, div_le_iff₀ p0]
  have wB : ‖w‖ ≤ B := pi fun j => le_of_eq_of_le (congrArg norm (by simp [hw, hθ, Matrix.mulVec]; ring)) (c j)
  have βw : ‖x.2.2 ᵥ* A ⬝ᵥ w‖ ≤ B + B * H := by
    rw [hw, dotProduct_sub, dotProduct_smul, ey, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, e₂, Matrix.vecMul_one]
    exact norm_sub_le_of_le a (norm_mul_le_of_le θB y)
  obtain ⟨j, tj⟩ := exists_norm_eq (x.2.2 ᵥ* A)
  have : ‖A *ᵥ w‖ ≤ (H ^ 2 * (1 + H) + n ^ 2 * H ^ 3) * B := pi fun k => le_of_mul_le_mul_left (a := l) (by
    have e : (x.2.2 ᵥ* A) j * (A *ᵥ w) k = A k j * (x.2.2 ᵥ* A ⬝ᵥ w) + x.2.2 ⬝ᵥ fun m => (A m j • A k - A k j • A m) ⬝ᵥ w := by
      rw [← Matrix.dotProduct_mulVec, show (fun m => (A m j • A k - A k j • A m) ⬝ᵥ w) = (A *ᵥ w) k • (A · j) - A k j • A *ᵥ w by ext; simp [Matrix.mulVec, mul_comm]]
      simp [Matrix.vecMul, mul_comm]
    have m : ‖fun m => (A m j • A k - A k j • A m) ⬝ᵥ w‖ ≤ n * (H * l * B) := pi fun m => by
      grw [norm_dot_le, wB, pi (B := H * l) fun r => le_of_eq_of_le (by simp [mul_comm]) (inv.2 m k j r)]
    refine (mul_le_mul_of_nonneg_right β (norm_nonneg _)).trans ?_
    grw [← tj, mul_assoc, ← norm_mul, e, norm_add_le, norm_mul, inv.1 k j, βw, norm_dot_le, m, α]; linarith) (by linarith)
  grw [show t = θ • A *ᵥ x.2.1 + A *ᵥ w by simp [hw, Matrix.mulVec_sub, Matrix.mulVec_smul, e₂], norm_add_le, norm_smul, θB, π, this, ← h₂ H H2]; linarith

end FormsAsCovers.Infinity.Polar
