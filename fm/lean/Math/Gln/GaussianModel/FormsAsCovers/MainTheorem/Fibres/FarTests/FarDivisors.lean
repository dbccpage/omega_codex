import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Finite.Defs

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Space Grand.Limit
open FormsAsCovers.Near.Copy (whole)

variable {P : Type} {G V W u : P → ℝ}

def clip (W u : P → ℝ) : P → ℝ := (u + W) ⊓ (2 : ℝ) • W ⊔ 0

def blend (V W u : P → ℝ) : P → ℝ := V * clip W u / (2 : ℝ) • W

theorem truncation_nonneg₂ : 0 ≤ clip W u := le_sup_right

theorem clip_le_two_smul (w : 0 ≤ W) : clip W u ≤ (2 : ℝ) • W := sup_le inf_le_right (smul_nonneg zero_le_two w)

theorem blend_nonneg (v : 0 ≤ V) (w : 0 ≤ W) : 0 ≤ blend V W u := fun p => div_nonneg (mul_nonneg (v p) (truncation_nonneg₂ p)) (mul_nonneg zero_le_two (w p))

theorem blend_le (v : 0 ≤ V) (w : 0 ≤ W) : blend V W u ≤ V :=
  fun p => div_le_of_le_mul₀ (mul_nonneg zero_le_two (w p)) (v p) (mul_le_mul_of_nonneg_left (clip_le_two_smul w p) (v p))

theorem blend_zero (v : 0 ≤ V) (l : V ≤ W) : blend V W 0 = (2⁻¹ : ℝ) • V := funext fun p => by
  obtain z | z := (show 0 ≤ W p from v.trans l p).eq_or_lt
  · simp [blend, show V p = 0 from le_antisymm ((l p).trans z.ge) (v p)]
  · simp [blend, clip, z.le, show W p ≤ 2 * W p by linarith]; field_simp

variable [Divisors P]

theorem dom_add {G' v} (a : (whole P).Dominates G u) (b : (whole P).Dominates G' v) : (whole P).Dominates (G + G') (u + v) :=
  ⟨add_add_add_comm G u G' v ▸ add_mem a.1 b.1, add_sub_add_comm G G' u v ▸ add_mem a.2 b.2⟩

theorem convex_ratio (a : (whole P).Dominates G u) (b : (whole P).Dominates G W) (l : |u| ≤ W) : IsConvex ((3 : ℝ) • G + u ^ 2 / W) := by
  obtain ⟨M, size⟩ := Divisors.exists_le b.1
  obtain ⟨M', size'⟩ := Divisors.exists_le b.convex
  refine Divisors.limit_mem fun ε e => ?_
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt e (M + M')
  obtain ⟨s, sub, fin, net⟩ := Metric.finite_approx_of_totallyBounded (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).totallyBounded √δ (by positivity)
  have pos (p) : 0 ≤ W p := (abs_nonneg _).trans (l p)
  have eq (t p) : (u ^ 2 / W) p - (2 * t * u p - t ^ 2 * W p) = (u p / W p - t) ^ 2 * W p := by
    obtain z | z := (pos p).eq_or_lt
    · simp [← z, abs_nonpos_iff.1 (z ▸ l p : |u p| ≤ 0)]
    · dsimp; field_simp; ring
  obtain ⟨v, c, up, low⟩ : ∃ v, (3 : ℝ) • G + v ∈ (whole P).Convex ∧ v ≤ u ^ 2 / W ∧ ∀ t ∈ s, ∀ p, 2 * t * u p - t ^ 2 * W p ≤ v p := by
    refine fin.induction_on_subset _ ⟨0, by simpa using (whole P).Convex.smul_mem zero_le_three b.convex, fun p => div_nonneg (sq_nonneg (u p)) (pos p), nofun⟩
      fun {t _} m _ _ ⟨v, c, up, low⟩ => ⟨v ⊔ fun p => 2 * t * u p - t ^ 2 * W p, ?_, sup_le up fun p => sub_nonneg.1 (eq t p ▸ mul_nonneg (sq_nonneg _) (pos p)),
        Set.forall_mem_insert.2 ⟨fun _ => le_sup_right, fun t m p => le_sup_of_le_left (low t m p)⟩⟩
    have := abs_le.2 (sub m)
    rw [add_sup]
    exact (whole P).sup_mem c (Set.mem_of_eq_of_mem (by ext; dsimp; ring)
      (add_mem (a.smul (c := 2 * t) (a := 2) (by simpa)).1 (b.smul (c := t ^ 2) (a := 1) (by simpa)).2))
  refine ⟨_, c, fun p => ?_⟩
  obtain ⟨t, m, near⟩ := Set.mem_iUnion₂.1 (net (a := u p / W p) (abs_le.1 (by rw [abs_div]; exact div_le_one_of_le₀ ((l p).trans (le_abs_self _)) (abs_nonneg _))))
  have := pos p; have := majorant_pos p
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub, abs_of_nonneg (sub_nonneg.2 (up p))]
  grw [← low t m p, eq, (Real.sq_lt.2 (abs_lt.1 near)).le, ← small, show W p ≤ (M + M') * majorant p by linarith [le_of_abs_le (size p), (abs_le.1 (size' p)).1, Pi.add_apply G W p]]
  linarith

theorem dom_sup {v} (a : (whole P).Dominates G u) (b : (whole P).Dominates G v) : (whole P).Dominates ((2 : ℝ) • G + u ⊔ v) (u ⊔ v) :=
  have c := add_sup u v G ▸ (whole P).sup_mem a.1 b.1
  ⟨Set.mem_of_eq_of_mem (by module) (add_mem c c), Set.mem_of_eq_of_mem (by module) (add_mem a.convex a.convex)⟩

def Fits (G u : P → ℝ) : Prop := ∃ H, (whole P).Dominates H u ∧ ∀ p, |H p| ≤ G p ∧ |u p| ≤ G p

namespace Fits
variable {G' v : P → ℝ}

theorem div (h : Fits G u) : u ∈ (whole P).Div := h.choose_spec.1.div

theorem mono (h : Fits G u) (l : G ≤ G') : Fits G' u := h.imp fun _ => .imp_right fun h p => ⟨(h p).1.trans (l p), (h p).2.trans (l p)⟩

theorem add (h : Fits G u) (k : Fits G' v) : Fits (G + G') (u + v) := let ⟨_, a, h⟩ := h; let ⟨_, b, k⟩ := k
  ⟨_, dom_add a b, fun p => ⟨(abs_add_le ..).trans (add_le_add (h p).1 (k p).1), (abs_add_le ..).trans (add_le_add (h p).2 (k p).2)⟩⟩

theorem smul (h : Fits G u) (c : ℝ) : Fits (|c| • G) (c • u) := let ⟨_, a, h⟩ := h
  ⟨_, a.smul le_rfl, fun p => by dsimp; grw [abs_mul, abs_mul, abs_abs, (h p).1, (h p).2]; simp⟩

theorem posPart (h : Fits G u) : Fits ((3 : ℝ) • G) (u ⊔ 0) := let ⟨H, a, h⟩ := h
  ⟨_, dom_sup a ⟨by simpa using a.convex, by simpa using a.convex⟩, fun p => by have := h p; simp only [Pi.add_apply, Pi.smul_apply, Pi.sup_apply, Pi.zero_apply, smul_eq_mul, abs_le] at this ⊢; grind⟩

theorem ratio (h : Fits G u) (k : Fits G' W) (l : |u| ≤ W) : Fits ((7 : ℝ) • (G + G')) (u ^ 2 / W) := by
  obtain ⟨⟨H, a, h⟩, H', b, k⟩ := And.intro h k
  have c := convex_ratio (G := H + H') (a.mono (by simpa using b.convex)) (b.mono (by simpa using a.convex)) l
  refine ⟨(6 : ℝ) • (H + H') + u ^ 2 / W, ⟨Set.mem_of_eq_of_mem (by module) ((whole P).Convex.add_mem c c),
    by simpa only [add_sub_cancel_right] using (whole P).Convex.smul_mem (by simp) (add_mem a.convex b.convex)⟩, fun p => ?_⟩
  have : |u p ^ 2 / W p| ≤ |u p| := by
    rw [abs_div, abs_pow, sq]; exact div_le_of_le_mul₀ (abs_nonneg _) (abs_nonneg _) (mul_le_mul_of_nonneg_left ((l p).trans (le_abs_self _)) (abs_nonneg _))
  replace this := And.intro (this.trans (h p).2) (And.intro (h p).1 (k p).1)
  dsimp; simp only [abs_le] at this ⊢
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem clip (h : Fits G W) (k : Fits G u) (w : 0 ≤ W) : Fits ((12 : ℝ) • G) (clip W u) := by
  convert (k.add h).posPart.add ((k.add (h.smul (-1))).posPart.smul (-1)) using 1
  · simp only [abs_neg, abs_one]; module
  · ext p; have : 0 ≤ W p := w p; dsimp [Fibres.clip]; grind

theorem blend (a : Fits G V) (b : Fits G W) (c : Fits G u) (v : 0 ≤ V) (l : V ≤ W) : Fits ((84 : ℝ) • G) (blend V W u) := by
  have w := v.trans l
  have k (e : ℝ) (one : |e| = 1) := ((b.clip c w).add (a.smul e)).ratio (b.smul 3) fun p => by
    dsimp; grw [abs_add_le, abs_mul, one, abs_of_nonneg (v p), abs_of_nonneg (truncation_nonneg₂ p), clip_le_two_smul w p, l p]; dsimp; linarith
  convert ((k 1 abs_one).smul (3 / 8)).add ((k (-1) (by simp)).smul (-(3 / 8))) using 1
  · norm_num [abs_of_pos]; module
  · ext p; dsimp [Fibres.blend]; ring

end Fits
end FormsAsCovers.Summit.Fibres
