import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.GeneratedHom
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Model.Laws
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Model.Steps
later_mathlib

open ValuedModule RankModule PlaceModule MetricLattice Filter Topology MeasureTheory Discrete
open scoped NNReal CatZeroCone

noncomputable section

namespace Gaussian.IsGaussianDegree

open RealFiltration

variable {K ρ κ : Type} [Field K] [Fintype ρ] [Fintype κ]
  {J : LabelledMatrixFun K (PartitionProfile × ℝ)} (hJ : IsGaussianDegree J) (x : PartitionProfile)
  (g : LocalPerm) (ξ : Site →₀ ℝ)

local notation "U" => IsConvexDegree.lattice (toIsConvexDegree hJ)
local notation "B" => PlaceModule.ball (IsConvexDegree.place (toIsConvexDegree hJ))

theorem dim_step_le (β : ℝ) : dim (hJ.step (frame g (ξ, β))) ≤ laplace (ξ, β + 1) := by
  let p := frame g (ξ, β)
  let q := frame g (ξ, β + 1)
  have below : hJ.stepLattice p 1 ≤ U p ⊔ B 1 Unit := by
    simpa using (hJ.stepLattice_le p 1 1).trans (sup_le_sup_right inf_le_right _)
  have shift : twist (-1) (U p ⊔ B 1 Unit) = U q ⊔ U 0 := by
    simp [p, q, frame, twist_sup, ← hJ.lattice_zero_neg, hJ.twist_lattice, Prod.zero_eq_mk]
  calc dim (hJ.step p)
    _ = val (hJ.stepLattice p 1) + Fintype.card Unit := rfl
    _ ≤ val (twist (-1) (U p ⊔ B 1 Unit)) := by simpa [val_twist] using val_mono below
    _ = pairDegree J q 0 := by rw [shift, hJ.val_lattice_sup_lattice]
    _ ≤ laplace (ξ, β + 1) := hJ.pairDegree_zero_le ..

theorem tail_le (b : ℝ) : |layerCakeIntegrand val (hJ.step ⟨g • .ofCoeffs ξ, -·⟩) b| ≤
    Real.exp (siteVariance ξ / 2 + 1 - |b|) := by
  rw [abs_layerCakeIntegrand_val]
  split_ifs with nonpos
  ·
    let S := hJ.step (frame g (ξ, -b))
    let S' := hJ.step (frame g (-ξ, b))
    have spans : ⊤ ≤ S ⊔ S' := hJ.top_le_step_zero.trans (by
      simpa [Prod.zero_eq_mk] using (hJ.step_add_mem_uIcc g (ξ, -b) (-ξ, b)).2)
    calc relVal ⊤ S ≤ relVal (S ⊔ S') S := relVal_mono spans le_rfl
      _ ≤ dim S' := by
          grw [relVal_of_ge le_sup_left, CompleteMetricLattice.val_sup_le, add_sub_cancel_left,
            val_eq_dim]
      _ ≤ _ := (hJ.dim_step_le ..).trans_eq (by simp [laplace, abs_of_nonpos nonpos]; ring)
  · calc _ = dim (hJ.step (frame g (ξ, -b))) := by simp [frame, relVal, val_eq_dim, dim_bot]
      _ ≤ _ := (hJ.dim_step_le ..).trans_eq (by simp [laplace, abs_of_pos (not_le.1 nonpos)]; ring)

def filtration : hJ.place.genericFibre.Filtration :=
  have antitone : Antitone (hJ.step ⟨x, -·⟩) := fun a b le =>
    ray_le_iff.2 fun _ => hJ.monotone_stepLattice x (neg_le_neg le)
  { step := (hJ.step ⟨x, -·⟩)
    antitone_step := antitone
    iInf_le_step a := ray_le_iff.2 fun n => hJ.le_stepLattice <| neg_surjective.forall.2 fun b lt =>
      ray_le_iff.1 (biInf_le (hJ.step ⟨x, -·⟩) (Set.mem_Iio.2 (neg_lt_neg_iff.1 lt))) n
    integrable_mul := by
      obtain ⟨g, ξ, rfl⟩ := x.exists_eq
      exact antitone.integrable_mul_of_tails_le_exp (hJ.tail_le g ξ) }

theorem filtration_smul (a : ℝ≥0) : hJ.filtration (a • x) = a • hJ.filtration x := by
  have of_ne {a : ℝ≥0} (ha : a ≠ 0) (x) : hJ.filtration (a • x) = a • hJ.filtration x :=
    RealFiltration.ext fun b => by
      simpa [step_smul ha, NNReal.smul_def a, mul_div_cancel₀, ha] using!
        hJ.step_nnreal_smul ha (x, -(b / a))
  obtain rfl | ha := eq_or_ne a 0
  ·
    simpa [RealFiltration.zero_smul, EuclideanCone.norm_smul, two_mul, EuclideanCone.norm_eq_zero]
      using congrArg norm (of_ne two_ne_zero 0)
  · exact of_ne ha x

theorem filtration_ofCoeffs_add (ξ η) :
    hJ.filtration (.ofCoeffs (ξ + η)) = hJ.filtration (.ofCoeffs ξ) ∔ hJ.filtration (.ofCoeffs η) :=
  eq_coneAdd_of_step_mem_uIcc fun a b => by
    simpa only [frame, one_smul, Prod.mk_add_mk, ← neg_add] using!
      hJ.step_add_mem_uIcc 1 (ξ, -a) (η, -b)

theorem variance_le : siteVariance ξ ≤ 2 ^ 18 * ‖hJ.filtration (g • .ofCoeffs ξ)‖ ^ 2 := by
  wlog variance : siteVariance ξ = 4 generalizing ξ
  ·
    obtain zero | pos := (siteVariance_nonneg (ξ := ξ)).eq_or_lt
    · simp [← zero, sq_nonneg]
    let c : ℝ≥0 := ⟨√(4 / siteVariance ξ), Real.sqrt_nonneg _⟩
    have square : (c : ℝ) ^ 2 = 4 / siteVariance ξ := Real.sq_sqrt (by positivity)
    have scaled := this (c • ξ) (by simp [NNReal.smul_def, square, pos.ne'])
    rw [PartitionProfile.ofCoeffs_smul, PartitionProfile.localPerm_nnreal_smul_comm] at scaled
    simpa [hJ.filtration_smul, EuclideanCone.norm_smul, mul_pow, mul_left_comm (2 ^ 18 : ℝ),
      NNReal.smul_def, square, pos] using scaled
  set x := g • PartitionProfile.ofCoeffs ξ
  let F := hJ.filtration x
  let P := 1 - val (F.step (-1))
  have often := calc (3 ^ 7)⁻¹
    _ ≤ Real.exp (-7) := by
        grw [Real.exp_neg, ← Real.exp_one_lt_three, Real.exp_one_pow, Nat.cast_ofNat]
    _ ≤ pairDegree J (x, 1) (0, 0) - pairDegree J (x, 1) (0, -7) :=
        hJ.le_pairDegree_sub g ξ variance
    _ ≤ 7 * P := by simpa [P, F, filtration] using! hJ.pairDegree_sub_le (x, 1) 7
  have chebyshev := calc P
    _ = relVal (RealFiltration.step 0 (-1 + 1)) (F.step (-1)) * 1 ^ 2 := by
        simp [P, relVal, step_zero, CompleteMetricLattice.val_top]
    _ ≤ dist 0 F ^ 2 := relVal_mul_sq_le 0 F _ zero_le_one
    _ = ‖F‖ ^ 2 := by rw [EuclideanCone.norm_def, dist_comm]
  linarith

def rayModel : GaussianModel K where
  M := hJ.place.genericFibre
  action := hJ.action.genericFibre
  filtration := hJ.filtration
  filtration_smul g x := RealFiltration.ext fun b => hJ.step_smul g (x, -b)
  filtration_nnreal_smul a x := hJ.filtration_smul x a
  filtration_ofCoeffs_add := hJ.filtration_ofCoeffs_add
  tail_le x r := by
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    exact (hJ.tail_le g ξ r).trans (Real.exp_le_exp.2 (by linarith [hJ.variance_le g ξ]))

theorem _root_.GaussianModel.exists_isGenerated (G : GaussianModel K) :
    ∃ (C : GaussianModel K) (φ : C.M.Hom G.M),
      C.IsGenerated ∧ ∀ x, φ.mapFiltration (C.filtration x) = G.filtration x := by
  obtain ⟨N, φ, action, S, equivariant, image, generated⟩ := exists_hom_generates G.step
    (Set.range_subset_iff.2 (mem_definableFrom _) G.top_mem_range_step) _
    fun g p => G.step_smul g p ▸ mem_definableFrom G.step _
  have antitone (x) : Antitone (S ⟨x, -·⟩) := fun a b le => by
    simpa [← φ.app_le_app_iff, image, GaussianModel.step] using (G.filtration x).antitone_step le
  let F (x) : N.Filtration := .ofValEqSum ![G.filtration x] _ (antitone x)
    (by simp [val_eq_dim, ← φ.dim_app, image, GaussianModel.step]) (by simp)
  have filtration_eq (x) : φ.mapFiltration (F x) = G.filtration x :=
    RealFiltration.ext fun b => (image (x, -b)).trans (congrArg _ (neg_neg b))
  have injective := φ.isometry_mapFiltration.injective
  let C : GaussianModel K :=
    { M := N
      action := action
      filtration := F
      filtration_smul g x :=
        injective (by simp [φ.mapFiltration_action equivariant, filtration_eq, G.filtration_smul])
      filtration_nnreal_smul c x :=
        injective (by simp [φ.mapFiltration_smul, filtration_eq, G.filtration_nnreal_smul])
      filtration_ofCoeffs_add ξ η :=
        injective (by simp [φ.mapFiltration_coneAdd, filtration_eq, G.filtration_ofCoeffs_add])
      tail_le x r := by
        grw [← φ.norm_mapFiltration, filtration_eq, ← G.tail_le, ← filtration_eq]
        exact (congrArg _ (RealFiltration.layerCakeIntegrand_val_map ..)).ge }
  have steps : S = C.step := funext fun p => congrArg (S ⟨p.1, ·⟩) (neg_neg p.2).symm
  exact ⟨C, φ, ⟨by rwa [steps] at generated⟩, filtration_eq⟩

def model : GaussianModel K := hJ.rayModel.exists_isGenerated.choose

instance : hJ.model.IsGenerated := hJ.rayModel.exists_isGenerated.choose_spec.choose_spec.1

def toRays : hJ.model.M.Hom hJ.place.genericFibre :=
  hJ.rayModel.exists_isGenerated.choose_spec.choose

theorem toRays_filtration : hJ.toRays.mapFiltration (hJ.model.filtration x) = hJ.filtration x :=
  hJ.rayModel.exists_isGenerated.choose_spec.choose_spec.2 x

theorem toRays_step (p) : hJ.toRays.app (hJ.model.step p) = hJ.step p :=
  congr(($(hJ.toRays_filtration p.1)).step (-p.2)).trans (congrArg (hJ.step ⟨_, ·⟩) (neg_neg _))

theorem dim_span_step (v : Matrix ρ κ K) (p : κ → PartitionProfile × ℝ) :
    dim (Sub.span v fun i => hJ.model.step (p i)) = dim (Sub.span v fun i => hJ.step (p i)) := by
  simp only [← hJ.toRays.dim_app, Hom.app_span, toRays_step]

end Gaussian.IsGaussianDegree
