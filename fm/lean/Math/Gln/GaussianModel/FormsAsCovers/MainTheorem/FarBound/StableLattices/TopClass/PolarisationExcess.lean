import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.WallTestNorms

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Scales
open Real (exp exp_pos)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests (Cox)

variable {P : Type} [Divisors P] {d e : ℕ} [NeZero d] {b : Band P} {Φ O : P → ℝ} {U : (convex P).Convex} {L : ℝ}

theorem eventually_excess (k : List (LinePolynomialData d b)) (e0 : 0 < e) (L0 : 0 < L) (cΦ : IsConvex Φ) (O0 : 0 ≤ O) : ∀ᶠ j : ℕ in atTop, ∀ K ∈ Set.Icc 1 (exp (j / 16)), ∀ N ≥ 1,
    ∀ ⦃F C⦄ ⦃f : LinePolynomialData d b → _⦄, (∀ x ∈ k, IsPure e N U F x (f x)) → IsConvex F → b.Under j (N / 2) C (lines k) → F ≤ Φ + (L * N) • (b.z + O) →
    (∀ p, 0 < b.V p → (∀ x ∈ k, |x.υ p| ≤ N * b.V p) → Φ p ≤ F p + L * N * (b.V p + b.z p)) →
      ∀ c ≥ exp (-(16 * e : ℝ)⁻¹ * j), ∃ g ∈ Set.Icc 0 ((exp (-(16 * e : ℝ)⁻¹ * j) * N) • (b.z + O)), IsConvex (c • Φ + g) ∧ ∀ᶠ H in Fibres.polars P, Always d H ((2 : ℝ) • (U.1 + K • points k) + (c • Φ + g)) {C}
        fun _ χ m => |product d H k f χ| ≤ 16 ^ Cox.const d 0 * (4 * b.B / K) ^ k.length * m := by
  have gap : 0 < 1 - exp (-1 / (4 * e)) := sub_pos.2 (Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by simp) (by positivity)))
  have r0 : 0 < (16 * e : ℝ)⁻¹ := by positivity
  have z0 p : 0 ≤ b.z p := (le_sup_right.trans b.eq.le) p
  filter_upwards [eventually_ge_atTop 2, eventually_beats r0 0 (2 / (1 - exp (-1 / (4 * e)))), eventually_beats r0 (2 * L) (2 * L * (4 + (1 - exp (-1 / (4 * e)))⁻¹))]
    with j two first second K ⟨K1, top⟩ N N1 F C f pure cF under upper lower c light
  have x1 : exp (-(16 * e : ℝ)⁻¹ * j) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 r0.le) j.cast_nonneg)
  have x0 := exp_pos (-(16 * e : ℝ)⁻¹ * j)
  have power : exp (-(16 * e : ℝ)⁻¹ * j) ^ e ≤ K⁻¹ := le_of_eq_of_le (by rw [← Real.exp_nat_mul, ← Real.exp_neg]; field_simp) (inv_anti₀ (by positivity) top)
  have fourth : exp (-j / (4 * e)) = exp (-(16 * e : ℝ)⁻¹ * j) ^ 4 := by rw [← Real.exp_nat_mul]; congr 1; ring
  generalize exp (-(16 * e : ℝ)⁻¹ * j) = x at *
  have more : IsConvex ((L * N) • ((2 * (j + 3) : ℝ) • b.z)) := (b.convex_z.const_mul (by positivity)).const_mul (by positivity)
  obtain ⟨G, ⟨lo, hi⟩, cG, bound⟩ := exists_norm (U := U) (e := e) (f := f) (F := F + (L * N) • ((2 * (j + 3) : ℝ) • b.z)) (c := 2 * L * N) (w := x ^ 2 / 2)
    (fun y m => ⟨(pure y m).1, (pure y m).2, fun l u => (((pure y m).3 l u).and (Tests.Space.eventually_nef (Y := FormsAsCovers.Near.Copy.whole P) more)).mono fun T ⟨h, n⟩ fit u R one nef =>
      h fit u R one (by convert add_mem nef n using 1; module)⟩) (cF.add more) K1 two under e0 cΦ N1 (by positivity) ⟨by positivity, by nlinarith⟩
    (le_trans (by gcongr; exact le_of_eq_of_le (by rw [fourth]; field_simp; ring) (mul_le_of_le_one_left x0.le first)) power) fun p l _ inside => by
      have pos := (l.trans_le (under.on l).1).trans_le (sub_le_self _ (mul_nonneg j.cast_nonneg (z0 p)))
      have := lower p pos inside; have : 0 ≤ L * N * b.V p := by positivity
      change _ ≤ F p + L * N * (2 * (j + 3) * b.z p) + _
      linarith [mul_nonneg (by positivity : 0 ≤ L * N) (z0 p)]
  have rest := cΦ.const_mul (sub_nonneg.2 ((pow_le_of_le_one x0.le x1 two_ne_zero).trans light))
  refine ⟨x ^ 2 • (G - Φ), ⟨smul_nonneg (by positivity) (sub_nonneg.2 lo), fun p => ?_⟩, (rest.add (cG.const_mul (sq_nonneg x))).congr fun _ => by dsimp; ring,
    bound.mono fun H l _ _ _ _ _ _ _ h E am big thick on => (l am ((big.add rest).congr fun _ => by dsimp; ring) thick on).trans_eq ?_⟩
  · have := z0 p; have : 0 ≤ O p := O0 p; have up : F p ≤ Φ p + L * N * (b.z p + O p) := upper p
    have le : G p - Φ p ≤ (2 * L * j + 2 * L * (4 + (1 - exp (-1 / (4 * e)))⁻¹)) * (N * (b.z p + O p)) := by
      grw [show G p ≤ max (F p + L * N * (2 * (j + 3) * b.z p)) (Φ p) + (1 - exp (-1 / (4 * e)))⁻¹ * (2 * L * N * b.z p) from hi p, up, ← max_add_add_right, ← max_sub_sub_right]
      have := inv_pos.2 gap
      generalize (1 - exp (-1 / (4 * e)))⁻¹ = y at this
      refine max_le ?_ ?_ <;> rw [← sub_nonneg] <;> ring_nf <;> positivity
    change x ^ 2 * (G p - Φ p) ≤ x * N * (b.z p + O p)
    grw [le]; linarith [mul_le_mul_of_nonneg_left second (by positivity : 0 ≤ x * N * (b.z p + O p))]
  rw [show (16 : ℝ) = 4 * 4 by norm_num, mul_pow 4]; ring

end FormsAsCovers.Summit.Far.Long

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Far.Global.Walls
open RamanujanBound Filter Transport Scales
open Real (exp exp_pos)
open Grand.Limit (Divisors IsConvex)
open Fibres (polars)

variable {P₀ P ι : Type} [Divisors P₀] [Divisors P] [Nonempty P₀] [Fintype ι] [DecidableEq ι] {d₀ d : ℕ} [NeZero d] {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d}
  {f : Line.Product ι X₀ X} {b : Band P} {k : List (LinePolynomialData d b)} (W : Walls f k)

def depth (n : ℕ) : ℕ := 64 * W.e * n

theorem tendsto_depth : Tendsto W.depth atTop atTop := tendsto_id.const_mul_atTop' (by simp [W.pos])

theorem exists_excess [f.IsPerfect] : ∃ M ≥ 0, ∀ R > 0, ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ w > (0 : ℕ), ∀ ⦃C⦄, b.Under (W.depth n) (w / 2) C (Scales.lines k) →
    ∃ g ∈ Set.Icc 0 ((w / 16 ^ n : ℝ) • (b.z + W.Z ∘ middle f)), letI G := (16 ^ n : ℝ)⁻¹ • W.fixed M + g; IsConvex G ∧ ∀ᶠ H in polars P, W.Bounded w H C G R (4 ^ n) B := by
  obtain ⟨⟨M, M0, near⟩, ⟨A, low⟩, ⟨s, s0, -, onto⟩, r, r0, points⟩ := And.intro ((eventually_ge_atTop 0).and W.eventually_round).exists (And.intro W.low (And.intro W.lines W.exists_points))
  obtain ⟨L, L1, first, second⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop A).and (eventually_ge_atTop (2 * M * Fintype.card ι / s)))).exists
  have := b.one_le; have z0 p : 0 ≤ b.z p := (le_sup_right.trans b.eq.le) p
  refine ⟨M, M0, fun R R0 => (eventually_ge_atTop (16 ^ Tests.Cox.const d 0 * (4 * b.B) ^ Fintype.card ι * cost d (2 * (R + r * R)))).mono fun B large => ?_⟩
  filter_upwards [W.tendsto_depth.eventually (Long.eventually_excess (U := W.U) (O := W.Z ∘ middle f) k W.pos (one_pos.trans_le L1) (W.convex_fixed M0) fun p => W.nonneg.2 (middle f p))]
    with n flat w pos C under
  have K1 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by simp)
  have e1 : (1 : ℝ) ≤ W.e := mod_cast W.pos
  have two : (16 ^ n : ℝ) ≤ exp (4 * n) := by
    grw [show (16 : ℝ) = (1 + 1) ^ 4 by norm_num, Real.add_one_le_exp, ← pow_mul, ← Real.exp_nat_mul]; simp
  have small : exp (-(16 * W.e : ℝ)⁻¹ * W.depth n) ≤ (16 ^ n)⁻¹ := le_of_eq_of_le (by rw [← Real.exp_neg, depth]; congr 1; push_cast; field_simp; ring) (inv_anti₀ (by simp) two)
  refine (flat (4 ^ n) ⟨K1, (le_trans (by gcongr; norm_num) two).trans (by rw [depth]; push_cast; grw [← e1]; exact le_of_eq (by ring_nf))⟩ w (Nat.one_le_cast.2 pos) (F := W.round w) (fun x m => (W.each x m).pure pos)
    (W.convex_round pos) under (fun p => ?_) (fun p l inside => ?_) _ small).imp fun g ⟨range, cv, k⟩ =>
      ⟨⟨range.1, range.2.trans (smul_le_smul_of_nonneg_right (by grw [small, div_eq_inv_mul]) fun p => add_nonneg (z0 p) (W.nonneg.2 (middle f p)))⟩, cv,
    k.mono fun H l _ _ _ _ _ _ _ h E am u thick on x y => (always_scale (R := 2 * (R + r * R)) l (by positivity) (by positivity) am u thick on ?_).trans
      (mul_le_mul_of_nonneg_right (by grw [← large, W.card, div_pow]; apply le_of_eq; ring) (size_nonneg ..))⟩
  · change _ ≤ W.S (middle f p) + M * tips f p + L * w * (b.z p + W.Z (middle f p))
    have : 0 ≤ W.Z (middle f p) := W.nonneg.2 _
    grw [← z0 p, zero_add, ← L1]; linarith [le_of_abs_le (near w pos p)]
  · have : tips f p ≤ Fintype.card ι * (w * b.V p / s) := (Finset.sum_le_card_nsmul _ _ _ fun i _ => by
      obtain ⟨x, m, e⟩ := onto i
      exact (le_div_iff₀' s0).2 (by simpa [← e, abs_of_pos s0] using inside x m)).trans_eq (nsmul_eq_mul ..)
    have z := z0 p
    change W.S (middle f p) + M * tips f p ≤ _
    linear_combination neg_le_of_abs_le (near w pos p) + 2 * M * this + (w * 1 : ℝ) * neg_le_of_abs_le (low p l) + w * b.z p * first + w * b.V p * second
  exact ((((x.add (y.const_mul r0)).add (points.const_mul (zero_le_one.trans K1))).const_mul zero_le_two).add cv).congr fun _ => by dsimp; ring

end FormsAsCovers.Summit.Far.Global.Walls
