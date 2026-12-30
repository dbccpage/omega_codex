import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Polynomial Filter Topology WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
section
variable {K : Type} [Field K] [DecidableEq K] {W : WeierstrassCurve.Affine K} (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) {x y x' y' z t : K}
include h1 h3
theorem collinear_points_slope_identities {a : W.Nonsingular x y} {b : W.Nonsingular x' y'} {c : W.Nonsingular z t} (e : some x y a + some x' y' b = some z t c) : ∃ l, y' - y = l * (x' - x) ∧ l ^ 2 = W.a₂ + (x + x' + z) ∧
    2 * l * (y - l * x) = W.a₄ - (x * x' + x * z + x' * z) ∧ (y - l * x) ^ 2 = W.a₆ + x * x' * z := by
  have n : ¬ (x = x' ∧ y = W.negY x' y') := fun o => some_ne_zero c (e.symm.trans (add_of_Y_eq o.1 o.2))
  rw [add_some n] at e
  have s := addPolynomial_slope a.1 b.1 n
  rw [(some.inj e).1, addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective, h1, h3] at s
  obtain ⟨-, s1, s2, s3⟩ := Cubic.mk.inj s
  refine ⟨W.slope x x' y y', ?_, by linear_combination -s1, by linear_combination -s2, by linear_combination -s3⟩
  by_cases o : x = x'
  · rw [Y_eq_of_Y_ne a.1 b.1 o fun q => n ⟨o, q⟩, o]; simp
  · have := sub_ne_zero.2 o
    rw [slope_of_X_ne o]; field
theorem nsmul_point_coords_mem_subfield (L : Subfield K) (a2 : W.a₂ ∈ L) (a4 : W.a₄ ∈ L) (m : x ∈ L) (m' : y ∈ L) (a : W.Nonsingular x y) (n : ℕ) : ∀ z t c, n • some x y a = some z t c → z ∈ L ∧ t ∈ L := by
  induction n with
  | zero => exact fun z t c e => (some_ne_zero c (e.symm.trans (zero_nsmul _))).elim
  | succ n i =>
    intro z t c e
    rw [succ_nsmul] at e
    rcases q : n • some x y a with _ | ⟨x', y', b⟩
    · rw [q, ← zero_def, zero_add] at e
      exact (some.inj e).1 ▸ (some.inj e).2 ▸ ⟨m, m'⟩
    obtain ⟨k, k'⟩ := i _ _ _ q
    rw [q] at e
    rw [add_some fun o => some_ne_zero c (e.symm.trans (add_of_Y_eq o.1 o.2))] at e
    have z0 := L.zero_mem
    have s : W.slope x' x y' y ∈ L := by
      simp only [WeierstrassCurve.Affine.slope, negY, h1, h3]
      split_ifs <;> apply_rules (transparency := .reducible) [sub_mem, add_mem, mul_mem, div_mem, neg_mem, pow_mem, ofNat_mem]
    rw [← (some.inj e).1, ← (some.inj e).2]
    simp only [addX, addY, negAddY, negY, h1, h3]
    constructor <;> apply_rules (maxDepth := 200) (transparency := .reducible) [sub_mem, add_mem, mul_mem, neg_mem, pow_mem]
end
theorem add_mem_or_sub_mem_of_add_or_neg_add_mem {A : Type} [AddCommGroup A] {G : AddSubgroup A} {a b c : A} (h : c + a ∈ G ∨ -c + a ∈ G) (g : c + b ∈ G ∨ -c + b ∈ G) : b + a ∈ G ∨ b - a ∈ G := by
  rcases h with h | h <;> rcases g with g | g
  · exact .inr (by convert sub_mem g h using 1; abel)
  · exact .inl (by convert add_mem g h using 1; abel)
  · exact .inl (by convert add_mem g h using 1; abel)
  · exact .inr (by convert sub_mem g h using 1; abel)
variable {K : Type} [NontriviallyNormedField K] {R : ℝ}
theorem false_of_norm_bounds_of_sq_eq_four_mul [IsUltrametricDist K] {a b c x y z : K} (r : 0 < R) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R ^ 2) (hc : ‖c‖ ≤ R ^ 3) (hy : R < ‖y‖) (hx : ‖y‖ ≤ ‖x‖) (hz : ‖z‖ ≤ R)
    (e : (b - (x * y + x * z + y * z)) ^ 2 = (4 : ℕ) * ((a + (x + y + z)) * (c + x * y * z))) : False := by
  have u : ∀ {a b : K} {s}, ‖a‖ ≤ s → ‖b‖ ≤ s → ‖a + b‖ ≤ s := fun h g => (IsUltrametricDist.norm_add_le_max ..).trans (max_le h g)
  have v : ∀ {a b : K} {s}, ‖a‖ < s → ‖b‖ < s → ‖a + b‖ < s := fun h g => (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt h g)
  have x0 := hy.trans_le hx
  have q : R ^ 2 < ‖x‖ * ‖y‖ := by nlinarith
  have e1 : ‖a + (x + y + z)‖ ≤ ‖x‖ := u (by linarith) (u (u le_rfl hx) (by linarith))
  have e2 : ‖c + x * y * z‖ ≤ ‖x‖ * ‖y‖ * R := u (by nlinarith) (by rw [norm_mul, norm_mul]; gcongr)
  have e3 : ‖b - (x * y + x * z + y * z)‖ ^ 2 ≤ 1 * (‖x‖ * (‖x‖ * ‖y‖ * R)) := by
    rw [← norm_pow, e, norm_mul, norm_mul]; gcongr; exact IsUltrametricDist.norm_natCast_le_one K 4
  have e4 : ‖-(b - (x * y + x * z + y * z))‖ < ‖x‖ * ‖y‖ := by
    rw [norm_neg]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) (e3.trans_lt ?_)
    have := mul_pos (mul_pos (r.trans x0) (r.trans x0)) (r.trans hy)
    nlinarith
  have e5 : ‖-z * (x + y)‖ ≤ R * ‖x‖ := by rw [norm_mul, norm_neg]; gcongr; exact u le_rfl hx
  have := v (v e4 (hb.trans_lt q)) (e5.trans_lt (by nlinarith))
  rw [← norm_mul] at this
  exact this.ne (congrArg _ (by ring))
variable [DecidableEq K] {W : WeierstrassCurve.Affine K} (h1 : W.a₁ = 0) (h3 : W.a₃ = 0)
variable (W R) in
def pointsNearOrigin : Set W.Point := {P | ∀ x y h, P = some x y h → R < ‖x‖}
include h1 h3
theorem exists_addSubgroup_pointsNearOrigin [IsUltrametricDist K] (r : 0 < R) (ha : ‖W.a₂‖ ≤ R) (hb : ‖W.a₄‖ ≤ R ^ 2) (hc : ‖W.a₆‖ ≤ R ^ 3) : ∃ G : AddSubgroup W.Point, ∀ P, P ∈ G ↔ P ∈ pointsNearOrigin R W := by
  refine ⟨⟨⟨⟨pointsNearOrigin R W, ?_⟩, fun _ _ h e => (some_ne_zero h e.symm).elim⟩, fun {P} m x y h e => m x _ _ ((neg_eq_iff_eq_neg.1 e).trans (neg_some h))⟩, fun _ => Iff.rfl⟩
  rintro (_ | ⟨x, y, a⟩) (_ | ⟨x', y', b⟩) m n
  · exact m
  · exact n
  · exact m
  intro z t c e
  obtain ⟨l, -, e1, e2, e3⟩ := collinear_points_slope_identities h1 h3 e
  have m := m _ _ _ rfl
  have n := n _ _ _ rfl
  by_contra! o
  have k : (W.a₄ - (x * x' + x * z + x' * z)) ^ 2 = (4 : ℕ) * ((W.a₂ + (x + x' + z)) * (W.a₆ + x * x' * z)) := by rw [← e1, ← e2, ← e3]; push_cast; ring
  rcases le_total ‖x‖ ‖x'‖ with s | s
  · exact false_of_norm_bounds_of_sq_eq_four_mul r ha hb hc m s o (by linear_combination k)
  · exact false_of_norm_bounds_of_sq_eq_four_mul r ha hb hc n s o k
theorem eventually_add_or_neg_add_mem_pointsNearOrigin (r : 0 < R) {u w : K} (a : W.Nonsingular u w) : ∀ᶠ x in 𝓝 u, ∀ y b, some u w a + some x y b ∈ pointsNearOrigin R W ∨ -some u w a + some x y b ∈ pointsNearOrigin R W := by
  obtain ⟨δ, d0, d⟩ : ∃ δ ≠ 0, δ = 2 * w ∨ 2 * w = 0 ∧ δ = 3 * u ^ 2 + 2 * W.a₂ * u + W.a₄ := by
    by_cases o : 2 * w = 0
    · exact ⟨_, fun q => by simpa [h1, h3, o, q] using ((nonsingular_iff' ..).1 a).2, .inr ⟨o, rfl⟩⟩
    · exact ⟨_, o, .inl rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ‖W.a₂‖ + (‖u‖ + (‖u‖ + 1) + R) := ⟨_, rfl⟩
  have n1 := norm_nonneg W.a₂
  have n2 := norm_nonneg u
  filter_upwards [(show ContinuousAt (fun x => 2 * C * ‖x - u‖) u by fun_prop).eventually_lt (g := fun _ => ‖δ‖) continuousAt_const (by simpa using d0), Metric.ball_mem_nhds u one_pos] with x s t y b
  by_contra! o
  simp only [pointsNearOrigin, Set.mem_ofPred, not_forall, not_lt] at o
  obtain ⟨⟨z, v, c, e, hz⟩, z', v', c', e', hz'⟩ := o
  obtain ⟨l, e0, e1, e2, -⟩ := collinear_points_slope_identities h1 h3 e
  obtain ⟨l', f0, f1, -⟩ := collinear_points_slope_identities h1 h3 (neg_some a ▸ e')
  have k : ∀ {l z : K}, ‖z‖ ≤ R → l ^ 2 = W.a₂ + (u + x + z) → ‖l‖ ≤ C := fun {l z} g e => by
    have : ‖l‖ ^ 2 ≤ C := by
      rw [← norm_pow, e, hC]
      exact norm_add_le_of_le le_rfl (norm_add_le_of_le (norm_add_le_of_le le_rfl (norm_le_of_mem_closedBall (Metric.ball_subset_closedBall t))) g)
    exact le_of_not_gt fun o => by nlinarith
  refine s.not_ge ?_
  rcases d with d | ⟨o, d⟩
  · rw [show δ = (l' - l) * (x - u) by rw [negY, h1, h3] at f0; linear_combination d + f0 - e0, norm_mul]
    gcongr
    linarith [norm_sub_le l' l, k hz e1, k hz' f1]
  · rw [show δ = (z - u) * (x - u) by linear_combination d - 2 * u * e1 - e2 + l * o, norm_mul]
    gcongr
    linarith [norm_sub_le z u]
theorem exists_nsmul_mem_of_isCompact [IsAlgClosed K] (r : 0 < R) (D : W.Δ ≠ 0) {G : AddSubgroup W.Point} (g : ∀ P, P ∈ G ↔ P ∈ pointsNearOrigin R W) {T : Set K} (c : IsCompact T) {P : W.Point}
    (h : ∀ (n : ℕ) x y a, n • P = some x y a → ‖x‖ ≤ R → x ∈ T) : ∃ M ≠ (0 : ℕ), M • P ∈ G := by
  by_contra! o
  have : ∀ n : ℕ, ∃ x y a, (n + 1) • P = some x y a ∧ ‖x‖ ≤ R := fun n => by simpa [g, pointsNearOrigin, and_comm] using o (n + 1) n.succ_ne_zero
  choose x y a e l using this
  obtain ⟨u, -, φ, m, t⟩ := c.tendsto_subseq fun n => h _ _ _ _ (e n) (l n)
  obtain ⟨w, q⟩ := IsAlgClosed.exists_pow_nat_eq (u ^ 3 + W.a₂ * u ^ 2 + W.a₄ * u + W.a₆) two_pos
  obtain ⟨N, k⟩ := eventually_atTop.1 (t.eventually (eventually_add_or_neg_add_mem_pointsNearOrigin h1 h3 r ((equation_iff_nonsingular_of_Δ_ne_zero D).1 ((equation_iff u w).2 (by simpa [h1, h3] using q)))))
  simp only [← g, Function.comp] at k
  have := add_mem_or_sub_mem_of_add_or_neg_add_mem (k N le_rfl _ (a _)) (k (N + 1) N.le_succ _ (a _))
  have s := m N.lt_succ_self
  rw [← e, ← e, ← add_nsmul, sub_eq_add_neg, ← sub_nsmul _ (Nat.succ_le_succ s.le)] at this
  exact this.elim (o _ (by omega)) (o _ (Nat.sub_ne_zero_of_lt (Nat.succ_lt_succ s)))
end ProPGrothendieck.CurveTowers.U
