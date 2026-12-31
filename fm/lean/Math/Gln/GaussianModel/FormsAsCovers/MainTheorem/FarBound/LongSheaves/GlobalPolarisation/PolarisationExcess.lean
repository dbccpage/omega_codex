import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.NormIndependence

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Scales
open Real (exp exp_pos)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests (Cox)

variable {P : Type} [Divisors P] {d e : ℕ} [NeZero d] {b : Band P} {Φ O : P → ℝ} {U : (convex P).Convex} {L c : ℝ}

theorem eventually_beats {r : ℝ} (pos : 0 < r) (a c : ℝ) : ∀ᶠ j : ℕ in atTop, (a * j + c) * exp (-r * j) ≤ 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ((((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 r pos).const_mul a).add
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 r pos).const_mul c)).eventually_le_const (u := 1) (by simp))] with j l
  simpa [add_mul, mul_assoc] using l

theorem eventually_flat (k : List (LinePolynomialData d b)) (e0 : 0 < e) (L0 : 0 < L) (c0 : 0 < c) (cΦ : IsConvex Φ) (O0 : 0 ≤ O) : ∀ᶠ j : ℕ in atTop, ∀ K ∈ Set.Icc 1 (exp (j / 16)), ∀ N ≥ 1,
    ∀ ⦃F C⦄ ⦃f : LinePolynomialData d b → _⦄, (∀ x ∈ k, IsPure e N U F x (f x)) → IsConvex F → b.Under j (N / 2) C (lines k) → F ≤ Φ + (L * N) • (b.V + b.z + O) →
    (∀ p, 0 < b.V p → (∀ x ∈ k, |x.υ p| ≤ N * b.V p) → Φ p ≤ F p + L * N * (b.V p + b.z p)) →
      ∃ g ∈ Set.Icc 0 ((exp (-(16 * e : ℝ)⁻¹ * j) * N) • (b.z + O)), IsConvex (c • Φ + g) ∧ ∀ᶠ H in Fibres.polars P, Always d H ((2 : ℝ) • (U.1 + K • points k) + (c • Φ + g)) {C}
        fun _ χ m => |product d H k f χ| ≤ 16 ^ Cox.const d 0 * (4 * b.B / K) ^ k.length * m := by
  have gap : 0 < 1 - exp (-1 / (4 * e)) := sub_pos.2 (Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by simp) (by positivity)))
  have r0 : 0 < (16 * e : ℝ)⁻¹ := by positivity
  have z0 p : 0 ≤ b.z p := (le_sup_right.trans b.eq.le) p
  filter_upwards [eventually_ge_atTop 2, eventually_beats r0 0 c⁻¹, eventually_beats r0 0 (2 / (1 - exp (-1 / (4 * e)))), eventually_beats r0 (2 * L) (2 * L * (4 + (1 - exp (-1 / (4 * e)))⁻¹))]
    with j two light first second K ⟨K1, top⟩ N N1 F C f pure cF under upper lower
  have x1 : exp (-(16 * e : ℝ)⁻¹ * j) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 r0.le) j.cast_nonneg)
  have x0 := exp_pos (-(16 * e : ℝ)⁻¹ * j)
  have power : exp (-(16 * e : ℝ)⁻¹ * j) ^ e ≤ K⁻¹ := le_of_eq_of_le (by rw [← Real.exp_nat_mul, ← Real.exp_neg]; field_simp) (inv_anti₀ (by positivity) top)
  have fourth : exp (-j / (4 * e)) = exp (-(16 * e : ℝ)⁻¹ * j) ^ 4 := by rw [← Real.exp_nat_mul]; congr 1; ring
  generalize exp (-(16 * e : ℝ)⁻¹ * j) = x at *
  have more : IsConvex ((L * N) • (-b.V + (2 * (j + 3) : ℝ) • b.z)) := (b.concave.add (b.convex_z.const_mul (by positivity))).const_mul (by positivity)
  obtain ⟨G, ⟨lo, hi⟩, cG, bound⟩ := exists_norm (U := U) (e := e) (f := f) (F := F + (L * N) • (-b.V + (2 * (j + 3) : ℝ) • b.z)) (c := 2 * L * N) (w := x ^ 2 / 2)
    (fun y m => ⟨(pure y m).1, (pure y m).2, fun l u => (((pure y m).3 l u).and (Tests.Space.eventually_nef (Y := FormsAsCovers.Near.Copy.whole P) more)).mono fun T ⟨h, n⟩ fit u R one nef =>
      h fit u R one (by convert add_mem nef n using 1; module)⟩) (cF.add more) K1 two under e0 cΦ N1 (by positivity) ⟨by positivity, by nlinarith⟩
    (le_trans (by gcongr; exact le_of_eq_of_le (by rw [fourth]; field_simp; ring) (mul_le_of_le_one_left x0.le first)) power) fun p l _ inside => by
      have := lower p ((l.trans_le (under.on l).1).trans_le (sub_le_self _ (mul_nonneg j.cast_nonneg (z0 p)))) inside
      change _ ≤ F p + L * N * (-b.V p + 2 * (j + 3) * b.z p) + _
      linarith [mul_nonneg (by positivity : 0 ≤ L * N) (z0 p)]
  have rest := cΦ.const_mul (sub_nonneg.2 ((pow_le_of_le_one x0.le x1 two_ne_zero).trans ((inv_mul_le_one₀ c0).1 (by simpa using light))))
  refine ⟨x ^ 2 • (G - Φ), ⟨smul_nonneg (by positivity) (sub_nonneg.2 lo), fun p => ?_⟩, (rest.add (cG.const_mul (sq_nonneg x))).congr fun _ => by dsimp; ring,
    bound.mono fun H l _ _ _ _ _ _ _ h E am big thick on => (l am ((big.add rest).congr fun _ => by dsimp; ring) thick on).trans_eq ?_⟩
  · have := z0 p; have : 0 ≤ O p := O0 p; have up : F p ≤ Φ p + L * N * (b.V p + b.z p + O p) := upper p
    have le : G p - Φ p ≤ (2 * L * j + 2 * L * (4 + (1 - exp (-1 / (4 * e)))⁻¹)) * (N * (b.z p + O p)) := by
      grw [show G p ≤ max (F p + L * N * (-b.V p + 2 * (j + 3) * b.z p)) (Φ p) + (1 - exp (-1 / (4 * e)))⁻¹ * (2 * L * N * b.z p) from hi p, up, ← max_add_add_right, ← max_sub_sub_right]
      have := inv_pos.2 gap
      generalize (1 - exp (-1 / (4 * e)))⁻¹ = y at this
      refine max_le ?_ ?_ <;> rw [← sub_nonneg] <;> ring_nf <;> positivity
    change x ^ 2 * (G p - Φ p) ≤ x * N * (b.z p + O p)
    grw [le]; linarith [mul_le_mul_of_nonneg_left second (by positivity : 0 ≤ x * N * (b.z p + O p))]
  rw [show (16 : ℝ) = 4 * 4 by norm_num, mul_pow 4]; ring

end FormsAsCovers.Summit.Far.Long
