import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.HarderNarasimhan.Frobenius
later_mathlib

open RankModule CatZeroCone EuclideanCone Function
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ParabolicBundle.LimitBundleFiltration

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] {ω ζ : LimitBundleFiltration X} {s s' : OnePoint K} {u u' x y y' : X}
  {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint K} {z : ι → X} {e : ℝ} {η η' : ℝ≥0}

variable (ζ s u x η) in
structure HasFullContactAt : Prop where
  pos : 0 < η
  fibre_eq : ζ.fibre s = u
  norm_eq : ‖ζ‖ = ‖u‖
  le_localParabolicDegree : η * ‖u‖ ^ 2 + ⟪x, u⟫ ≤ localParabolicDegree s (η • u ∔ x) ζ

section Frobenius

variable {p j : ℕ} [Fact p.Prime] [CharP K p]

local notation "φ" => RationalMap.pow K (p ^ j)
local notation "q" => (p : ℝ≥0) ^ j

theorem mul_localParabolicDegree_le_pullback_pow (root : φ s' = s) :
    q * localParabolicDegree s y ω ≤ localParabolicDegree s' (q • y) (ω.pullback φ) := by
  rw [← root, RationalMap.pow_apply]
  exact mod_cast mul_localParabolicDegree_le_pullback _ y ω
    (RationalMap.le_multiplicity_pow_char p j s')

theorem HasFullContactAt.pullback (h : ω.HasFullContactAt s u x η) (root : φ s' = s) :
    (ω.pullback φ).HasFullContactAt s' u (q • x) (q * η) where
  pos := mul_pos (NeZero.pos _) h.pos
  fibre_eq := by rw [fibre_pullback, root, h.fibre_eq]
  norm_eq := by rw [norm_pullback, h.norm_eq]
  le_localParabolicDegree := by
    grw [mul_smul, ← smul_coneAdd, ← mul_localParabolicDegree_le_pullback_pow root,
      ← h.le_localParabolicDegree,
      EuclideanCone.inner_smul_left]
    exact le_of_eq (by push_cast; ring)

theorem DegreeLE.pullback_pow {ν ν' : ι → OnePoint K}
    (h : ω.DegreeLE (∑ v, localParabolicDegree (ν v) (z v) ω - e)) (root : ∀ v, φ (ν' v) = ν v) :
    (ω.pullback φ).DegreeLE
      (∑ v, localParabolicDegree (ν' v) (q • z v) (ω.pullback φ) - q * e) := by
  refine (h.pullback φ).mono ?_
  grw [← mul_localParabolicDegree_le_pullback_pow (root _), ← Finset.mul_sum,
    RationalMap.pow_degree, mul_sub]
  simp

end Frobenius

variable [DecidableEq ι] {i : ι}

theorem dist_harderNarasimhanFiltration₂_update_le :
    dist (harderNarasimhanFiltration₂ ν (update z i x)) (harderNarasimhanFiltration₂ ν (update z i y)) ≤ dist x y := by
  grw [dist_harderNarasimhanFiltration₂_le]
  simp [update_apply, apply_ite₂ dist]

namespace HasFullContactAt

variable (full : ζ.HasFullContactAt (ν i) u (z i) η)
include full

theorem add_le_inner_harderNarasimhanFiltration₂_update
    (h : ω.DegreeLE (∑ v, localParabolicDegree (ν v) (z v) ω - e)) :
    e + η * ⟪ζ, ω⟫ ≤ ⟪ω, harderNarasimhanFiltration₂ ν (update z i (η • u ∔ z i))⟫ := by
  have near : dist (η • u ∔ z i) (z i) ≤ ‖η • ζ‖ := by
    simp only [dist_coneAdd_self, EuclideanCone.norm_smul, full.norm_eq, le_rfl]
  have start : localParabolicDegree (ν i) (z i) ζ ≤ ⟪z i, u⟫ := by
    grw [localParabolicDegree_le_inner_fibre, full.fibre_eq]
  have steepest : ‖η • ζ‖ ^ 2 ≤
      localParabolicDegree (ν i) (η • u ∔ z i) (η • ζ) -
        localParabolicDegree (ν i) (z i) (η • ζ) := by
    simp only [EuclideanCone.norm_smul, localParabolicDegree_smul_right, full.norm_eq]
    linear_combination (η : ℝ) * (full.le_localParabolicDegree + start)
  have gain : η * ⟪ζ, ω⟫ ≤
      localParabolicDegree (ν i) (η • u ∔ z i) ω - localParabolicDegree (ν i) (z i) ω := by
    simpa only [EuclideanCone.inner_smul_left] using
      inner_le_localParabolicDegree_sub _ ω near steepest
  set z' := update z i (η • u ∔ z i)
  have raised : ∑ v, localParabolicDegree (ν v) (z' v) ω - ∑ v, localParabolicDegree (ν v) (z v) ω =
      localParabolicDegree (ν i) (η • u ∔ z i) ω - localParabolicDegree (ν i) (z i) ω := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i] <;> simp +contextual [z']
  have test : ∑ v, localParabolicDegree (ν v) (z' v) ω - ω.degree ≤ ⟪ω, harderNarasimhanFiltration₂ ν z'⟫ :=
    parabolicDegree_le_inner_harderNarasimhanFiltration₂ ν z' ⟨_, h⟩
  linarith [h.degree_le]

section Balanced

variable (balanced : harderNarasimhanFiltration₂ ν z = 0)
    (h : ζ.DegreeLE (∑ v, localParabolicDegree (ν v) (z v) ζ))
include balanced h

theorem harderNarasimhanFiltration₂_update : harderNarasimhanFiltration₂ ν (update z i (η • u ∔ z i)) = η • ζ := by
  set H := harderNarasimhanFiltration₂ ν (update z i (η • u ∔ z i))
  have short := calc ‖H‖
    _ = dist H (harderNarasimhanFiltration₂ ν (update z i (z i))) := by rw [update_eq_self, balanced, norm_def]
    _ ≤ η * ‖ζ‖ := by
        grw [dist_harderNarasimhanFiltration₂_update_le, dist_coneAdd_self, EuclideanCone.norm_smul, full.norm_eq]
  have seen : η * ‖ζ‖ ^ 2 ≤ ⟪ζ, H⟫ := by
    simpa [← inner_self] using full.add_le_inner_harderNarasimhanFiltration₂_update (e := 0) (by simpa)
  refine eq_of_norm_sq_add_norm_sq_le_two_mul_inner ?_
  grw [short, EuclideanCone.norm_smul, EuclideanCone.inner_smul_right, inner_comm, ← seen]
  · exact le_of_eq (by ring)
  · exact EuclideanCone.norm_nonneg _

theorem inner_fibre_le_inner (full' : ω.HasFullContactAt (ν i) u' (z i) η')
    (h' : ω.DegreeLE (∑ v, localParabolicDegree (ν v) (z v) ω)) : ⟪u, u'⟫ ≤ ⟪ζ, ω⟫ := by
  have closer : dist (η • ζ) (η' • ω) ^ 2 ≤ dist (η • u) (η' • u') ^ 2 := by
    grw [← full.harderNarasimhanFiltration₂_update balanced h, ← full'.harderNarasimhanFiltration₂_update balanced h',
      dist_harderNarasimhanFiltration₂_update_le, dist_coneAdd_right_le]
  simp only [dist_sq_eq, EuclideanCone.norm_smul, full.norm_eq, full'.norm_eq, inner_smul_smul,
    sub_le_sub_iff_left] at closer
  simpa [full.pos, full'.pos] using closer

end Balanced

omit full in
theorem inner_le_inner_fibre {τ : ι → ℝ≥0} (full : ζ.HasFullContactAt (ν i) u (τ i • y) η)
    (opposite : IsOpposite y y') (splits : Splits y y' u) {c : ℝ} (le : -c ≤ ⟪ω.fibre s, y'⟫)
    (h : ω.DegreeLE (∑ v, localParabolicDegree (ν v) (τ v • y) ω - (∑ v, τ v) * c)) :
    ⟪ζ, ω⟫ ≤ ⟪u, ω.fibre s⟫ := by
  set w := ω.fibre s
  set T := ∑ v, τ v
  set x := η • u
  let z' := update (τ · • y) i (x ∔ τ i • y)
  have tested : T * c + η * ⟪ζ, ω⟫ ≤ ⟪ω, harderNarasimhanFiltration₂ ν z'⟫ :=
    add_le_inner_harderNarasimhanFiltration₂_update (z := (τ · • y)) full h
  have weights : z' = fun v => (Pi.single i 1 : ι → ℝ≥0) v • x ∔ τ v • y := funext fun v => by
    obtain rfl | ne := eq_or_ne v i <;> simp [z', *, EuclideanCone.zero_smul]
  have constant : harderNarasimhanFiltration₂ ν z' = const (x ∔ T • y) := by
    simp [weights, harderNarasimhanFiltration₂_smul_coneAdd_smul, T]
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 full.pos)
  calc η * ⟪ζ, ω⟫ = T * c + η * ⟪ζ, ω⟫ + T * -c := by ring
    _ ≤ ⟪w, x ∔ T • y⟫ + ⟪w, T • y'⟫ := by
        grw [tested, constant, inner_const_le_inner_fibre _ s, EuclideanCone.inner_smul_right, le]
    _ ≤ ⟪w, x⟫ := by
        grw [inner_add_inner_le,
          ((splits.smul η).smul_pair T).coneAdd_coneAdd_eq_self (opposite.smul T)]
    _ = η * ⟪u, w⟫ := by rw [EuclideanCone.inner_smul_right, inner_comm]

end HasFullContactAt

end ParabolicBundle.LimitBundleFiltration
