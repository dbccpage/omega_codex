import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.DigitUniformTuple
import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.DigitInduction
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Discrete CatZeroCone EuclideanCone Finset DigitHeight.DigitWeight WittVanishing
  ParabolicBundle FiltrationCone Subring ModP
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace DigitHeight.HeightScales

variable {F σ : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] {n j : ℕ}
  (S : HeightScales F n)

theorem ht_digitPoint_window_le {l : ℝ} (hl : l ∈ Set.Icc 2⁻¹ (3 / 2)) (hj : j ≤ n)
    {V : SampleSpace → Unit → 𝓞 F} (full : S.HasFullNorm (fun _ => .window j l (3 * l)) V)
    (small : ∀ ω, V ω () ∈ logHouseBall ⊥ (2 * S.U ^ 3)) :
    S.ht (S.digitPoint (fun _ => .window j l (3 * l)) V) ≤ S.J / S.U ^ 29 := by
  lift l to ℝ≥0 using hl.1.trans' (by norm_num)
  choose k k_le eq using fun ω => exists_intCast_eq (small ω)
  obtain rfl : V = (SplittingHoms.intCoordinates F Unit).hom ∘ fun ω _ => k ω :=
    funext₂ fun ω _ => (eq ω).symm
  have short (ω) : |k ω| ≤ (S.sideRatio ^ 3 : ℕ) := by
    grw [← Nat.pow_le_pow_right (NeZero.pos _) (Nat.le_succ 2)]
    rify
    grw [k_le, ← S.sideRatio_mem.1, ← Real.exp_nat_mul, Nat.cast_two]
  grw [ht_digitPoint_window_le_pow hl hj (fun ω _ => short ω) full,
    pow_le_pow_right₀ (by norm_num) hj, S.pow_le_W S.scales.le_monomial]
  exact S.scales.le_monomial

open DigitProfile in
theorem ht_digitPoint_window_three_halves_le {l : ℝ} (hl : l ∈ Set.Icc 2⁻¹ (3 / 2)) (hj : j ≤ n)
    (X : S.DigitUniformTuple Unit) (small : ∀ ω, X ω () ∈ logHouseBall ⊥ (S.U ^ 3)) :
    S.ht (S.digitPoint (fun _ => .window j l (3 / 2)) X) ≤ 2 * (S.J / S.U ^ 29) := by
  obtain ⟨T, indep, small_T, noise, -⟩ := S.exists_independent_mem_ball Unit X.isLocal
  let w (lo hi : ℝ) : Unit → DigitProfile := fun _ => window j lo hi
  have inside {lo hi hi'} (left : 2⁻¹ ≤ lo) (right : hi ≤ hi') :
      w lo hi ≤ fun _ => window n 2⁻¹ hi' := fun _ =>
    (window_mono left right).trans (onLowDigits_le_onLowDigits hj _)
  have end_mem : 3 * l ∈ Set.Icc (3 / 2) (9 / 2) := ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have union : S.HasFullNorm (w 2⁻¹ (3 * l)) T := noise.of_le (inside le_rfl end_mem.2)
  have both : S.HasFullNorm (w 2⁻¹ (3 * l) + w l (3 / 2)) (X + T) :=
    (add_comm (⇑T) X ▸ union.add_of_independent indep).of_le_smul (c := 2) fun _ => by
      simp only [w, Pi.add_apply]
      grw [two_smul, window_mono hl.1 end_mem.1]
  have periods : w 2⁻¹ (3 * l) + w l (3 / 2) = w 2⁻¹ (3 * 2⁻¹) + w l (3 * l) :=
    funext fun _ => window_add_window hl.1 hl.2 end_mem.1
  have cut : S.ht (S.digitPoint (w l (3 / 2)) X) ≤
      S.ht (S.digitPoint (w 2⁻¹ (3 * l) + w l (3 / 2)) (X + T)) :=
    (X.hasFullNorm.of_le (inside hl.1 le_rfl)).lipschitzHeight_le_of_cut union both
      (fun _ => window_eq_add_inf hl.1 end_mem.1) indep.symm
  have small_sum (ω) : X ω () + T ω () ∈ logHouseBall ⊥ (2 * S.U ^ 3) :=
    add_mem_logHouseBall (small ω) (small_T ω _) S.scales.le_monomial S.scales.le_monomial
  rw [periods] at both cut
  grw [cut, both.digitPoint_add, ht, lipschitzHeight_coneAdd_le, two_mul]
  exact add_le_add (S.ht_digitPoint_window_le (by norm_num) hj (both.of_le (by simp [w])) small_sum)
    (S.ht_digitPoint_window_le hl hj (both.of_le (by simp [w])) small_sum)

open DigitProfile in
theorem ht_point_low_le_of_small (hj : j ≤ n) (X : S.DigitUniformTuple Unit)
    (small : ∀ ω, X ω () ∈ logHouseBall ⊥ (S.U ^ 3)) :
    S.ht (X.point fun _ => low n j) ≤ S.J / S.U ^ 28 := by
  let a := column (fun _ : Unit => j) 2⁻¹ (3 / 2)
  let p (γ) := S.ht (S.digitPoint (a γ) X)
  have full (γ) : S.HasFullNorm (a γ) X :=
    X.hasFullNorm.of_le_smul (exists_le_smul_window (isSupportedIn_column fun _ => hj)).choose_spec
  have add (γ δ) : p (γ + δ) ≤ p γ + p δ := by
    have sum : S.HasFullNorm (a γ + a δ) X := map_add a .. ▸ full _
    simpa only [p, map_add, sum.digitPoint_add] using lipschitzHeight_coneAdd_le
  have smul (c : ℝ≥0) (γ) : p (c • γ) = c * p γ := by
    simp only [p, ht, map_smul, digitPoint_smul, lipschitzHeight_smul]
  have bounded (δ) (le : δ ≤ 1) := calc p δ
    _ ≤ S.Λ * ‖S.digitPoint (a δ) X‖ := by
        simpa [lipschitzHeight_zero, norm_def] using
          lipschitzHeight_le_add_dist (A := S.toFiltrationCone) (Λ := S.Λ) (T := 0) (y := 0)
    _ ≤ S.Λ * √(profileInner (a 1) (a 1)) := by
        grw [S.norm_digitPoint_le (full δ).isCompactlySupported,
          profileInner_mono (full 1).isCompactlySupported (column_mono le) (column_mono le)]
  have level (t : ℝ≥0) : p (.indicator 1 {μ | t < Profile.ramp 2 μ} (measurableSet_lt
      measurable_const (Profile.measurable _))) ≤ 2 * (S.J / S.U ^ 29) := by
    have mem : max 2⁻¹ (min t (3 / 2) : ℝ) ∈ Set.Icc 2⁻¹ (3 / 2) := by norm_num
    refine .trans_eq' (S.ht_digitPoint_window_three_halves_le mem hj X small)
      (congrArg (S.ht <| S.digitPoint · X) ?_)
    ext _ d μ
    simp [a, column_apply, window_apply, Set.indicator_apply, Profile.ramp, ← NNReal.coe_lt_coe]
    grind only [t.coe_nonneg]
  calc _ = p (.ramp 2) := by
        simp only [p, DigitUniformTuple.point, coe_low hj]
        rfl
    _ ≤ (2 : ℕ) * (2 * (S.J / S.U ^ 29)) :=
        Profile.le_mul_of_superlevelSet add smul bounded (by simp [Profile.ramp]) level
    _ ≤ S.J / S.U ^ 28 := S.scales.le_monomial

variable {S} in
theorem ht_point_le_of_small {E : S.DigitUniformTuple σ} {A} (h : S.IsModerate A)
    (small : ∀ α, A α ≠ 0 → ∀ ω, E ω α ∈ logHouseBall ⊥ (S.U ^ 3)) :
    S.ht (E.point A) ≤ S.J / S.U ^ 24 := by
  let p (A) := S.ht (E.point A)
  have zero : p 0 = 0 := by simp [p, E.point_zero, lipschitzHeight_zero]
  have add (A B) : p (A + B) ≤ p A + p B := by
    simpa only [p, E.point_add] using lipschitzHeight_coneAdd_le
  have lowest {j} (pos : 0 < j) (hj : j ≤ n) : (low n j).1 0 1 = 1 := by
    norm_num [coe_low hj, pos, ← NNReal.coe_inj, band_eq_indicator_Ioc]
  have linear (α) (ne : A α ≠ 0) (a : DigitWeight n) :
      p (Pi.single α a) ≤ a.1 0 1 * (S.J / S.U ^ 28) := by
    induction a using induction with
    | low j hj =>
      obtain rfl | pos := j.eq_zero_or_pos
      · simp [zero]
      · simpa [p, E.point_single, lowest pos hj] using
          S.ht_point_low_le_of_small hj _ (small α ne)
    | add a b ha hb =>
      grw [Pi.single_add, add, ha, hb]
      simp [add_mul]
    | smul t a ha =>
      simpa [p, Pi.single_smul, E.point_smul, lipschitzHeight_smul, mul_assoc] using
        mul_le_mul_of_nonneg_left ha t.coe_nonneg
  have J_pos := S.J_pos
  have entry (α) : p (Pi.single α (A α)) ≤ S.U * (S.J / S.U ^ 28) := by
    obtain eq | ne := eq_or_ne (A α) 0
    · rw [eq, Pi.single_zero, zero]
      positivity
    · have le : (A α).1 0 1 ≤ S.U := by simpa [lowest S.depth_pos] using h.le α 0 1
      grw [linear α ne, le, NNReal.coe_natCast]
  calc p A ≤ ∑ _α : σ, S.U * (S.J / S.U ^ 28) := by
        grw [← univ_sum_single A, le_sum_of_subadditive p zero.le add, entry]
    _ ≤ S.J / S.U ^ 24 := by
        grw [sum_const, card_univ, nsmul_eq_mul, h.card_le]
        exact S.scales.le_monomial

end DigitHeight.HeightScales
