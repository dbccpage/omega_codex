import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.ChartsAbsorbPoles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.HalfBall.TwoUnits

noncomputable section
namespace FormsAsCovers.Summit.Far.Scales.Ball.Lens
open Filter Boxes

variable {P I : Type} [Finite I] {z V e e' a t : P → ℝ} {graph : P → ℂ} {𝒰 : Set (P → ℝ)} {w : ℝ} {l : ℕ} {B : Ball z V graph 𝒰 w l} (L : B.Lens e e') (g : I → P → ℝ)

def Near (C : ℝ) (p : P) : Prop := 0 < B.wide p ∨ B.Region e e' p ∧ 0 < e p ∧ C * e p < V p ∧ ‖L.b p - L.γ‖ ≤ L.r

def Fills : Prop := ∃ C > 0, ∀ p, L.Near C p → ∀ i, V p ≤ C * (g i p + C * (z p + e p))

variable (B e) in
def _root_.FormsAsCovers.Summit.Far.Scales.Ball.Ends (n : ℕ) (T : ℝ) (p : P) : Prop := 0 < B.y n p ∧ (0 < B.wide p ∨ 0 < e p ∧ T * e p < V p ∧ T * e p < B.y n p)

theorem eventually_near (C) : ∀ᶠ n in atTop, ∀ᶠ T in atTop, ∀ p, B.Ends e n T p → B.Region e e' p ∧ L.Near C p := by
  obtain ⟨A, legs⟩ := L.legs
  filter_upwards [L.dot L.pos] with n ⟨M, dot⟩
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop M, eventually_ge_atTop C] with T a m c p h
  obtain h | ⟨pos, deep, high⟩ := h.2
  · exact ⟨.inl h, .inl h⟩
  have legs := legs p pos (by grw [a]; exact deep)
  have region : B.Region e e' p := .inr ⟨legs.1, by linarith⟩
  refine ⟨region, .inr ⟨region, pos, by grw [c]; exact deep, by_contra fun far => high.not_ge ?_⟩⟩
  grw [dot p region, if_neg far, L.apart pos, zero_add, zero_add, m]

variable {L g}

theorem Fills.exists_units (h : L.Fills g) {φ : P → ℝ} : ∃ u ∈ L.units, ∃ q ∈ L.units, ∀ δ > 0, ∃ k M : ℕ, (∀ p, 0 < B.wide p → M * z p < u p - k * q p → ‖graph p - B.β‖ ≤ δ) ∧
    ∃ v ∈ L.units, ∀ᶠ n in atTop, ∃ b : ℕ, ∀ᶠ T in atTop, ∀ A, ∀ᶠ c : ℝ in atTop, ∀ p, B.Ends e n T p → φ p ∈ Set.Icc (z p + e p) (A * (z p + e p)) → letI v := v p + b * φ p
      0 ≤ v ∧ min v (B.y n p) ≤ c * (z p + e p) ∧ (∀ i, B.y n p ≤ c * (v + g i p)) ∧ ∀ t ≤ z p, B.y n p ≤ c * (v + (u p - k * q p - M * t)) := by
  obtain ⟨⟨C, C0, fills⟩, u, mu, q, mq, ⟨E, under⟩, narrow, clears⟩ := And.intro h L.exists_units
  obtain ⟨G, G0, band⟩ := L.band
  refine ⟨u, mu, q, mq, fun δ δ0 => ?_⟩
  obtain ⟨k, M, narrow⟩ := narrow δ δ0
  obtain ⟨v, mv, clears⟩ := clears k
  refine ⟨k, ⌈M⌉₊, fun p i lt => narrow p i ?_, v, mv, ?_⟩
  · have z0 := i.trans_le ((B.shape _ (by simp)).1 p)
    grw [show e p = 0 from (L.nonneg.2 p).eq_of_not_lt' (z0.ne' <| L.apart ·), add_zero, Nat.le_ceil M]; exact lt
  generalize ⌈M⌉₊ = M
  filter_upwards [clears, L.eventually_near C] with n clears near
  obtain ⟨N, N0, clears⟩ := ((eventually_gt_atTop 0).and clears).exists
  obtain ⟨x, x0, X, X0, under⟩ : ∃ x > 0, ∃ X ≥ 0, ∀ p, B.Region e e' p → L.Near C p → ∀ i, u p + N * (z p + e p) ≤ x * (g i p + X * (z p + e p)) := by
    refine ⟨(|E| + 1) * C, by positivity, C + ((|E| + 1) * G + |E * (E - G)| + N) / ((|E| + 1) * C), by positivity, fun p r near i => ?_⟩
    have pos : 0 ≤ z p + e p := add_nonneg (L.nonneg.1 p) (L.nonneg.2 p)
    have : 0 ≤ |E| + 1 - E := by linarith [le_abs_self E]
    have eq := mul_div_cancel₀ ((|E| + 1) * G + |E * (E - G)| + N) (show (|E| + 1) * C ≠ 0 by positivity)
    linear_combination under p r + (|E| + 1 - E) * (band p r).1 + (|E| + 1) * fills p near i + (z p + e p) * le_abs_self (E * (E - G)) - (z p + e p) * eq
  obtain ⟨b, big⟩ := exists_nat_ge (N + X + M)
  refine ⟨b, near.mono fun T near A => ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (N * x), eventually_ge_atTop (N + b * A)] with c c₁ c₂ c₃ p ends mem
  obtain ⟨region, near⟩ := near p ends
  obtain ⟨low, meet, kill⟩ := clears p region
  have pos : 0 ≤ z p + e p := add_nonneg (L.nonneg.1 p) (L.nonneg.2 p)
  have sum : (N + X + M) * (z p + e p) ≤ b * φ p := by grw [big, mem.1]
  have p₁ := mul_nonneg N0.le pos; have p₂ := mul_nonneg X0 pos; have p₃ := mul_nonneg M.cast_nonneg pos
  have more {a u v : ℝ} (a0 : 0 < a) (h : B.y n p ≤ a * u) (x : a ≤ c) (y : u ≤ v) : B.y n p ≤ c * v :=
    h.trans (mul_le_mul x y (pos_of_mul_pos_right (ends.1.trans_le h) a0.le).le (a0.le.trans x))
  refine ⟨by linarith only [low, sum, p₂, p₃], min_le_iff.2 ((min_le_iff.1 meet).imp (fun h => by grw [h, mem.2, ← c₃]; exact le_of_eq (by ring)) fun h => by grw [h, c₁]),
    fun i => more (mul_pos N0 x0) (by grw [(kill _ (.head _)).2, under p region near i, ← mul_assoc]) c₂ (by linarith only [low, sum, p₃]), fun t le =>
    more N0 (kill _ (.tail _ (.head _))).2 c₁ ?_⟩
  linarith only [sum, p₂, mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg le (L.nonneg.2 p)) M.cast_nonneg]

end FormsAsCovers.Summit.Far.Scales.Ball.Lens
