import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.LowCostFlag

noncomputable section
namespace FiniteCoverTheory.Cost.Target
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory ProbabilityTheory Set Filter Plane.Band

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (T : Target P)

theorem exists_box : ∀ᶠ x : ℝ in atTop, ∀ (R ε : ℝ) (F : Z → L.SubspaceFlag), T.reach * Real.log x ≤ R → ε ∈ Ioc 0 (1 / 2) → x⁻¹ ≤ ε ^ 100 → Fine R x F →
    (∀ z, (F z).In P.ConstW) → (∀ z ∈ T.zone R, ∃ v, (F z).law = gaussianReal 0 v ∧ |(v : ℝ) - 1| ≤ ε ^ 100) →
    (∀ y ∈ T.zone R, ∀ z ∈ T.zone R, (∃ π : GaussianInt, T.χ z = T.χ y * π) → d2 (F y) (F z) ≤ ε ^ 100) →
      ∃ Y, T.FunctionalBoundedBy x⁻¹ Y ∧ d2 Y (T.B.cells F) ≤ ε ∧ T.Imitates x R F Y ∧ Size (ε⁻¹ ^ 100) Y := by
  obtain ⟨C, C0, box⟩ := T.eventually_boxOf
  filter_upwards [box, T.eventually_dist_cells, eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop C]
    with x box near x1 lx xC R ε F r ⟨ε0, ε1⟩ xε f c law frob
  have i1 := inv_le_one_of_one_le₀ x1
  let S : Source := ⟨x⁻¹ ^ 6, -(5 : ℕ) * Real.log x, by positivity, pow_le_one₀ (by positivity) i1, by push_cast; linarith⟩
  have s : S.Suits x R := ⟨le_rfl, by simp only [S, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le x1), inv_pow, le_rfl],
    by simp only [S]; push_cast; nlinarith [show (1000 : ℝ) ≤ T.reach from mod_cast T.le_reach]⟩
  have half (m n : ℕ) : ε ^ (m + n) ≤ ε ^ m * (1 / 2) ^ n := by rw [pow_add]; gcongr
  replace law z (m : z ∈ T.zone R) : Diffuse (F z) ∧ Size 6 (F z) := by
    obtain ⟨v, e, l⟩ := law z m
    rw [abs_le] at l
    exact ⟨diffuse_of_gaussian e (by linarith [half 0 100]), (Size.of_gaussian e).mono (by
      linarith [(Real.sqrt_le_left two_pos.le).2 (by linarith [half 0 100] : (v : ℝ) ≤ 2 ^ 2)])⟩
  obtain ⟨b, p, lo, hi⟩ : ∃ b : ℕ, 0 < b ∧ 1 ≤ b * ε ^ 10 ∧ b * ε ^ 10 ≤ 2 := ⟨⌈(ε ^ 10)⁻¹⌉₊, by positivity, by grw [← Nat.le_ceil, inv_mul_cancel₀ (by positivity)],
    by grw [Nat.ceil_lt_add_one (by positivity), add_mul, inv_mul_cancel₀ (by positivity)]; linarith [half 0 10]⟩
  have b1 : (1 : ℝ) ≤ b := mod_cast p
  have b3 : 3 * (b : ℝ) ^ 2 ≤ ε⁻¹ ^ 100 := by
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (half 20 80) (sq_nonneg (b : ℝ)), pow_le_pow_left₀ (by positivity) hi 2]
  have bx : (b : ℝ) ^ 2 ≤ x := by rw [inv_pow] at b3; linarith [inv_le_of_inv_le₀ (by positivity) xε, sq_nonneg (b : ℝ)]
  have bb := le_self_pow₀ b1 two_ne_zero
  obtain ⟨cheap, im, size⟩ := box s f c b (fun z n => (law z (mem_of_source s n)).1) p bx
  refine ⟨_, cheap.mono ?_, ?_, im, size.mono (by linarith)⟩
  · grw [bb, bx, xC, show S.h = (x⁻¹ ^ 3) ^ 2 from pow_mul _ 3 2, Real.sqrt_sq (by positivity)]; exact le_of_eq (by field_simp)
  have w : CellIn P.IsSubspaceOfW F := ⟨f.1, fun z t => (c z t).2⟩
  obtain ⟨φ, ro, d⟩ := exists_rounds (A := fun t => T.spread S (f.1.comp (· t)) (c · t)) (y := T.B.cells F) (η := 5 * ε ^ 25) p fun t => by
    refine le_of_sq_le_sq ((T.d2_spread_le ..).trans ?_) (by positivity)
    rw [T.B.fibred.cellFlag_apply w]
    refine (near (η := 4 * ε ^ 50) s r (f.comp (· t)) _ (by positivity) fun y m z n e => ?_).trans (by linarith [half 50 50, pow_pos ε0 50])
    have := (law y m).1.excess_le_of_diffuse_of_dist_le (z := F z) (pow_pos ε0 50).le ((GaussianFoundations.Flag.dist_le_d2 ..).trans (by simpa [← pow_mul] using frob y m z n e)) t
    rw [dist_eq_excess_add_excess]; linarith
  have e : d2 ((T.B.cells F).comp φ ro.score) (T.B.cells F) ≤ (1 + 6 ^ 2) / b := by
    rw [← T.B.fibred.cellFlag_comp w]
    exact T.B.fibred.d2_cellFlag_le ⟨f.1.comp (·.comp φ ro.score), fun z => (w.2 z).comp T.B.fibred.lat _⟩ w (by positivity) (.of_forall fun z n =>
      ro.d2_le (by positivity) (by simp) (law z ((targetProfileOn_ne_zero.1 n).imp_right fun o => abs_le.2 ⟨by linarith [o.1, s.near, S.low], by linarith [o.2, s.near, S.low]⟩)).2)
  refine (d2_triangle ..).trans ((add_le_add d e).trans ?_)
  have : (1 + 6 ^ 2 : ℝ) / b ≤ 37 * ε ^ 10 := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith [half 1 9, half 1 14, mul_le_mul_of_nonneg_right hi (pow_pos ε0 15).le]

end FiniteCoverTheory.Cost.Target
