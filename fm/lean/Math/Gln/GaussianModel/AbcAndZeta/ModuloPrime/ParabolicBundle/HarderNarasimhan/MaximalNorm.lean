import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.HarderNarasimhan.Frobenius
later_mathlib

open RankModule CatZeroCone EuclideanCone OnePoint
open scoped NNReal RealInnerProductSpace

namespace ParabolicBundle

open LimitBundleFiltration

variable {K : Type} [Field K] {M : RankModule K} {ι : Type} [Fintype ι]
    {ν : OnePoint ι ↪ OnePoint K}

local notation "N" => (Fintype.card ι : ℝ≥0)

variable [Infinite K] {X : Type*} [CatZeroCone X] [WeightCone K M X] {w u : X} {s : OnePoint K}

theorem harderNarasimhanFibre_elim_const :
    harderNarasimhanFibre ν (·.elim w fun _ => u) s = w ∔ N • u := by
  have weights (v : OnePoint ι) :
      (v.elim w fun _ => u) = v.elim (1 : ℝ≥0) 0 • w ∔ v.elim (0 : ℝ≥0) 1 • u := by
    cases v <;> simp [EuclideanCone.zero_smul]
  rw [harderNarasimhanFibre, funext weights, harderNarasimhanFiltration₂_smul_coneAdd_smul, fibre_const]
  simp [sum_eq_apply_infty_add_sum]

variable {x : ι → X}

local notation "ξ" => harderNarasimhanFiltration₂ ν fun v => OnePoint.elim v w x
local notation "y" => harderNarasimhanFibre ν fun v => OnePoint.elim v w x

theorem harderNarasimhanFibre_eq_coneAdd_smul_of_sum_norm_sq_le
    (le : ∑ a : ι, ‖w ∔ N • x a‖ ^ 2 ≤ N * ‖ξ‖ ^ 2) (a : ι) : y (ν a) = w ∔ N • x a := by
  have gradient := isGradientOn_harderNarasimhanFiltration₂ ν fun v => OnePoint.elim v w x
  let c := localParabolicDegree (ν ∞) w ξ - (ξ).degree
  have norm_sq : ‖ξ‖ ^ 2 = c + ∑ a : ι, localParabolicDegree (ν a) (x a) ξ := by
    rw [← gradient.apply_self_eq_norm_sq, parabolicDegree, sum_eq_apply_infty_add_sum,
      sub_add_eq_add_sub]
    rfl
  have le_inner (a : ι) : c + N * localParabolicDegree (ν a) (x a) ξ ≤ ⟪y (ν a), w ∔ N • x a⟫ := by
    have rest : c ≤ ⟪y (ν a), w⟫ :=
      (localParabolicDegree_sub_degree_le_inner_const _ gradient.mem w).trans
        (inner_const_le_inner_fibre ..)
    grw [rest, localParabolicDegree_le_inner_fibre, ← inner_add_inner_le,
      EuclideanCone.inner_smul_right,
      inner_comm (x a), fibre_harderNarasimhanFiltration₂]
  have near (a : ι) : dist (y (ν a)) (w ∔ N • x a) ^ 2 ≤
      ‖ξ‖ ^ 2 + ‖w ∔ N • x a‖ ^ 2 - 2 * (c + N * localParabolicDegree (ν a) (x a) ξ) := by
    grw [dist_sq_eq, le_inner, harderNarasimhanFibre, norm_fibre_le]
    exact EuclideanCone.norm_nonneg _
  have total : ∑ a : ι, dist (y (ν a)) (w ∔ N • x a) ^ 2 ≤ 0 :=
    calc _ ≤ _ := Finset.sum_le_sum fun a _ => near a
      _ = ∑ a : ι, ‖w ∔ N • x a‖ ^ 2 - N * ‖ξ‖ ^ 2 := by
          simp [Finset.sum_add_distrib, ← Finset.mul_sum, norm_sq]
          ring
      _ ≤ 0 := sub_nonpos.2 le
  simpa using (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans total

end ParabolicBundle
