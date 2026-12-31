import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.LimitBundleFiltration
import Gln.GaussianModel.AbcAndZeta.Foundations.Sections.LocalDegree

open Filter Topology RankModule CatZeroCone EuclideanCone EuclideanCone.Ultralimit RealFiltration
  MetricLatticeHom
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ParabolicBundle

open WeightCone LimitBundleFiltration BundleFiltration

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] (s : OnePoint K)

variable (X) in
def limitLocalPairing : BusemannPairing (LimitBundleFiltration X) 1 :=
  (localPairing s).atScales _ (scale_pos X)

@[irreducible] def localParabolicDegree (z : X) (ξ : LimitBundleFiltration X) : ℝ :=
  (limitLocalPairing X s).pair ξ (const z)

theorem tendsto_localDegree_div_scale {z : X} {ξ : LimitBundleFiltration X} {x : ℕ → M.Filtration}
    {ζ : ℕ → BundleFiltration M} (hx : Represents x (toUltralimit z)) (hζ : Represents ζ ξ) :
    Tendsto (fun k => (ζ k).localDegree s (scale X k • x k) / scale X k) (hyperfilter ℕ)
      (𝓝 (localParabolicDegree s z ξ)) := by
  simpa only [localParabolicDegree, localDegree, RealFiltration.map_smul] using!
    (localPairing s).tendsto_atScales _ hζ (represents_mapUltralimit _ hx)

variable (z z' : X) (ξ η : LimitBundleFiltration X)

theorem localParabolicDegree_zero_left : localParabolicDegree s (0 : X) ξ = 0 := by
  rw [localParabolicDegree, LimitBundleFiltration.const_zero, BusemannPairing.zero_right]

theorem localParabolicDegree_smul_right (c : ℝ≥0) :
    localParabolicDegree s z (c • ξ) = c * localParabolicDegree s z ξ := by
  simp only [localParabolicDegree, BusemannPairing.smul_left]

theorem localParabolicDegree_sub_sub_le :
    localParabolicDegree s z ξ - localParabolicDegree s z' ξ -
      (localParabolicDegree s z η - localParabolicDegree s z' η) ≤ dist z z' * dist ξ η := by
  unfold localParabolicDegree
  grw [sub_sub_sub_comm, BusemannPairing.sub_sub_le, (isConeEmbedding_const X).isometry.dist_eq,
    one_mul, mul_comm]

theorem localParabolicDegree_sub_le_norm_mul_dist :
    localParabolicDegree s z ξ - localParabolicDegree s z η ≤ ‖z‖ * dist ξ η := by
  simpa only [localParabolicDegree_zero_left, sub_zero, EuclideanCone.norm_def] using
    localParabolicDegree_sub_sub_le s z 0 ξ η

variable {z z' ξ} in
theorem inner_le_localParabolicDegree_sub (near : dist z' z ≤ ‖ξ‖)
    (gain : ‖ξ‖ ^ 2 ≤ localParabolicDegree s z' ξ - localParabolicDegree s z ξ) :
    ⟪ξ, η⟫ ≤ localParabolicDegree s z' η - localParabolicDegree s z η := by
  simpa only [localParabolicDegree, one_mul] using (limitLocalPairing X s).inner_le_pair_sub η
    (((isConeEmbedding_const X).isometry.dist_eq ..).trans_le near)
      (by simpa only [localParabolicDegree, one_mul] using gain)

theorem localParabolicDegree_le_norm_mul_norm : localParabolicDegree s z ξ ≤ ‖z‖ * ‖ξ‖ := by
  grw [localParabolicDegree, le_of_abs_le (BusemannPairing.abs_pair_le ..),
    LimitBundleFiltration.norm_const, one_mul]

@[fun_prop] theorem continuous_localParabolicDegree :
    Continuous (localParabolicDegree s z : LimitBundleFiltration X → ℝ) := by
  unfold localParabolicDegree
  fun_prop

theorem mul_localParabolicDegree_le_pullback {φ : RationalMap K} {t : OnePoint K} {c : ℕ}
    (hc : c ≤ φ.multiplicity s t) : c * localParabolicDegree t z ξ ≤
      localParabolicDegree s ((c : ℝ≥0) • z) (ξ.pullback φ) := by
  obtain rfl | pos := eq_zero_or_pos c
  · simp [EuclideanCone.zero_smul, localParabolicDegree_zero_left]
  obtain rfl := RationalMap.apply_eq_of_le_multiplicity pos.ne' hc
  obtain ⟨x, R, hx, integral⟩ := exists_hasIntegerJumps z
  obtain ⟨ζ, hζ, generated⟩ := ξ.exists_hasFiniteDegreeSteps
  have scaled : Represents ((c : ℝ≥0) • x ·) (toUltralimit ((c : ℝ≥0) • z)) :=
    (isConeEmbedding_toUltralimit X).map_smul c z ▸ hx.smul c
  have stage (k) : c * ((ζ k).localDegree (φ s) (scale X k • x k) / scale X k) ≤
      localDegree s (scale X k • (c : ℝ≥0) • x k)
        ((ζ k).map (Subbundle.pullback φ)) / scale X k := by
    grw [← mul_div_assoc, (generated k).mul_localDegree_le _ (integral k) pos hc,
      smul_comm (c : ℝ≥0)]
  exact le_of_tendsto_of_tendsto' ((tendsto_localDegree_div_scale _ hx hζ).const_mul _)
    (tendsto_localDegree_div_scale s scaled (represents_mapUltralimit _ hζ)) stage

theorem localParabolicDegree_le_inner_fibre : localParabolicDegree s z ξ ≤ ⟪z, ξ.fibre s⟫ := by
  obtain ⟨x, R, hx, integral⟩ := exists_hasIntegerJumps z
  obtain ⟨ζ, hζ, generated⟩ := ξ.exists_hasFiniteDegreeSteps
  have stage (k) : (ζ k).localDegree s (scale X k • x k) / scale X k ≤
      ⟪x k, (ζ k).map (Subbundle.fibre s)⟫ := by
    grw [(generated k).localDegree_le _ (integral k), EuclideanCone.inner_smul_left]
    simp [(scale_pos X k).ne']
  calc _ ≤ ⟪toUltralimit z, ξ.limitFibre s⟫ :=
        le_of_tendsto_of_tendsto' (tendsto_localDegree_div_scale s hx hζ)
          (hx.tendsto_inner (represents_mapUltralimit _ hζ)) stage
    _ ≤ _ := by grw [inner_comm, inner_limitFibre_le, inner_comm]

variable {s z ξ} in
theorem fibre_eq_of_le_localParabolicDegree
    (h : ‖z‖ ^ 2 + ‖ξ‖ ^ 2 ≤ 2 * localParabolicDegree s z ξ) : ξ.fibre s = z := by
  refine eq_of_norm_sq_add_norm_sq_le_two_mul_inner ?_
  grw [norm_fibre_le, add_comm, h, localParabolicDegree_le_inner_fibre, inner_comm]
  exact EuclideanCone.norm_nonneg _

theorem localParabolicDegree_const : localParabolicDegree s z (const z') = ⟪z, z'⟫ := by
  refine ((localParabolicDegree_le_inner_fibre s z _).trans_eq (by rw [fibre_const])).antisymm ?_
  grw [localParabolicDegree, ← BusemannPairing.inner_le, inner_const_const, one_mul, inner_comm]

theorem localParabolicDegree_add_inner_le :
    localParabolicDegree s z ξ + ⟪const z', ξ⟫ ≤ localParabolicDegree s (z ∔ z') ξ := by
  simpa only [localParabolicDegree, LimitBundleFiltration.const_coneAdd, one_mul] using
    (limitLocalPairing X s).pair_add_inner_le_pair_coneAdd_of_pair_le ξ <| by
    rw [← localParabolicDegree, localParabolicDegree_const, inner_const_const, inner_comm, one_mul]

theorem mul_localParabolicDegree_add_le {a b : ℝ≥0} (sum : a + b = 1) :
    a * localParabolicDegree s z ξ + b * localParabolicDegree s z' ξ ≤
      localParabolicDegree s (a • z ∔ b • z') ξ := by
  obtain ⟨x, hx⟩ := exists_represents (toUltralimit z)
  obtain ⟨x', hx'⟩ := exists_represents (toUltralimit z')
  obtain ⟨ζ, hζ⟩ := exists_represents ξ
  have embeds := isConeEmbedding_toUltralimit X
  have mean : Represents (fun k => a • x k ∔ b • x' k) (toUltralimit (a • z ∔ b • z')) := by
    simpa only [embeds.map_coneAdd, embeds.map_smul] using (hx.smul a).coneAdd (hx'.smul b)
  let degree (k y) := localDegree s (scale X k • y) (ζ k) / scale X k
  have stage (k) : a * degree k (x k) + b * degree k (x' k) ≤ degree k (a • x k ∔ b • x' k) := by
    simp only [degree, ← mul_div_assoc, ← add_div, smul_coneAdd, smul_comm (scale X k)]
    grw [mul_localDegree_add_le s _ (ζ k) _ sum]
  exact le_of_tendsto_of_tendsto' (((tendsto_localDegree_div_scale s hx hζ).const_mul _).add
    ((tendsto_localDegree_div_scale s hx' hζ).const_mul _))
      (tendsto_localDegree_div_scale s mean hζ) stage

end ParabolicBundle
