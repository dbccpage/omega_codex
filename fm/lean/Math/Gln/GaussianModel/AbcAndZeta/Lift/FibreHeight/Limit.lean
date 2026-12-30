import Gln.GaussianModel.AbcAndZeta.Lift.Adelic.FiltrationHeight
import Gln.GaussianModel.AbcAndZeta.Lift.FibreHeight.Poles
later_mathlib

open NumberField ParabolicBundle ValuedModule RankModule Finset
open scoped NNReal

theorem Nat.mul_log_le_mul_sqrt (ρ : ℕ) (a : ℝ≥0) :
    ρ * (5 + Real.log (1 + a * ρ)) ≤ (5 + 2 * √(1 + a)) * (ρ * √ρ) := by
  obtain rfl | one_le : ρ = 0 ∨ (1 : ℝ) ≤ ρ := mod_cast ρ.eq_zero_or_pos
  · simp
  have log_le := calc Real.log (1 + a * ρ)
    _ ≤ Real.log ((1 + a) * ρ) := Real.log_le_log (by positivity) (by linarith)
    _ ≤ 2 * √((1 + a) * ρ) := by
        grw [← Real.log_le_self (Real.sqrt_nonneg _), Real.log_sqrt (by positivity)]
        exact le_of_eq (by ring)
  calc _ ≤ ρ * (5 * √ρ + 2 * √((1 + a) * ρ)) := by
        grw [log_le, ← Real.one_le_sqrt.2 one_le, mul_one]
    _ = _ := by
        rw [Real.sqrt_mul (by positivity)]
        ring

variable {F : Type} [Field F] [NumberField F]

theorem PoleDiscs.exists_height_harderNarasimhanAt_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {b : ι → OnePoint (𝓞 F)} {s : 𝓞 F} {σ : Option ι → ℝ≥0}
    (Λ : PoleDiscs (Option.elim · (.some s) b) σ) (A : AdelicModel F) :
    ∃ C : ℝ, ∀ {D : ParabolicStructure A.M ι},
      D.HasIntegralMarkedPointsAvoiding A.definableSubspaces b s 1 → ∀ I η,
      letI y := D.harderNarasimhanAt (s : F)
      letI ht (u) := A.height u - A.lattices.pair I u η
      ht y ≤ ∑ v : ι, (ht (D.weightedFlag v) + Real.log (σ v) / 2 * ‖D.weightedFlag v‖ ^ 2) +
        Real.log (σ none) / 2 * ‖y‖ ^ 2 + C * (D.totalJumpBound * √D.totalJumpBound) := by
  obtain ⟨a, small⟩ := Λ.exists_isSmallOnDisc
  let n := Fintype.card (Option ι)
  refine ⟨2 * n * (5 + 2 * √(1 + n * a)), fun {D} point I η => ?_⟩
  set ρ := D.totalJumpBound
  set y := D.harderNarasimhanAt (s : F)
  set z := D.weightedFlag
  let r (w) := Real.log (σ w)
  let ϱ (k : Option ι × Fin ρ) := Real.exp (-(k.2 + 1 / 2) * r k.1)
  have sum_orders (m : ℕ) : ∑ j : Fin m, -(j + 1 / 2 : ℝ) = -(m ^ 2 / 2) := by
    induction m <;> simp_all [Fin.sum_univ_castSucc]
    ring
  have volume := calc ∑ k, Real.log (ϱ k)
    _ = ∑ w, (∑ j : Fin ρ, -(j + 1 / 2 : ℝ)) * r w := by
        simp only [ϱ, Real.log_exp, Fintype.sum_prod_type, sum_mul]
    _ = -(ρ ^ 2 / 2) * (r none + ∑ v : ι, r v) := by rw [sum_orders, ← mul_sum, Fintype.sum_option]
  obtain ⟨B, inverse⟩ := Λ.exists_inverse_coeffMatrix ρ
  have jump_le (v) : D.jumpBound v ≤ ρ := single_le_sum_of_canonicallyOrdered (mem_univ v)
  have rank_eq : n * ρ = ∑ _ : ι, ρ + ρ := by simp [n, add_mul]
  have small_marked (v : ι) := point.markedPoint_eq v ▸ Real.log_inv _ ▸ small ρ v
  obtain ⟨g, small_centre⟩ := small ρ none
  have off : ↑(s : F) ∉ Set.range D.markedPoint := by simpa using point.notMem
  let β (u) := A.lattices.pair I u η
  have capacity : A.height y + ∑ k, Real.log (ϱ k) - β (y.translate ρ) ≤
      ∑ v : ι, (A.height (z v) - β ((z v).translate (D.jumpBound v)) +
        r v / 2 * (‖z v‖ ^ 2 - ρ ^ 2)) +
        r none / 2 * (‖y‖ ^ 2 - ρ ^ 2) + 2 * (n * ρ) * (1 + (4 + Real.log (1 + n * ρ * a))) := by
    have law := A.degree.height_harderNarasimhanAt_le Λ.isSection_principalPart inverse
      (fun _ => Real.exp_pos _) (s := I) (η := η) point.stepsIn jump_le rank_eq small_marked
      (by simp) off (c := 1) (by simp) small_centre
      fun _ _ _ => by simpa using A.lattices.mapsLattices_pow ..
    simpa [ϱ, neg_div, -Fintype.card_option, -tsub_le_iff_right, -sum_sub_distrib] using! law
  have translate (u t) : β (u.translate t) = β u + t * A.lattices.degreeChange I η ⊤ := by
    simp only [β, GlobalLattices.pair, GlobalLattices.degreeChange, mul_add, mul_sum,
      FiltrationPairing.translate_left, sum_add_distrib, mul_left_comm]
  have ranges : ∑ v, (D.jumpBound v : ℝ) = ρ := (Nat.cast_sum ..).symm
  have cancelled : A.height y - β y ≤ ∑ v : ι, (A.height (z v) - β (z v) + r v / 2 * ‖z v‖ ^ 2) +
      r none / 2 * ‖y‖ ^ 2 + 2 * n * (ρ * (5 + Real.log (1 + n * ρ * a))) := by
    simp only [translate, mul_sub, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_div,
      ranges] at capacity ⊢
    linear_combination capacity - volume
  have error : ρ * (5 + Real.log (1 + n * ρ * a)) ≤ (5 + 2 * √(1 + n * a)) * (ρ * √ρ) :=
    mul_right_comm (n : ℝ) a ρ ▸ ρ.mul_log_le_mul_sqrt (n * a)
  linear_combination cancelled + 2 * n * error
