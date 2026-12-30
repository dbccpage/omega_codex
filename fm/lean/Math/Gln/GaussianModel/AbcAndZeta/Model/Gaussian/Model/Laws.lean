import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Model.Basic
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Model.ConditionalProjection
import Gln.ForMathlib.CatZeroCone.Opposite
import Gln.ForMathlib.CatZeroCone.FiniteSum
import Gln.ForMathlib.ValuedLattice.RealFiltration.Action
import Gln.GaussianModel.AbcAndZeta.Foundations.Filtration.Split

open Discrete Discrete.PartitionProfile ValuedModule RankModule MeasureTheory ProbabilityTheory
  CatZeroCone EuclideanCone Finset
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {K : Type} [Field K]

namespace GaussianModel

variable (G : GaussianModel K) {ι : Type} [Fintype ι]

instance : MulAction Symmetry (G.M.Sub ι) where
  smul g := (G.action g).app
  one_smul A := show (G.action 1).app A = A by simp
  mul_smul g h A := congr(($(map_mul G.action g h)).app A)

instance : IsValuedAction Symmetry (G.M.Sub ι) where
  smul_inf g := (G.action g).app_inf
  smul_top g := (G.action g).app_top
  val_smul g := (G.action g).dim_app

instance : MulAction LocalPerm (G.M.Sub ι) := .compHom _ Symmetry.ofLocalPerm

instance : IsValuedAction LocalPerm (G.M.Sub ι) where
  smul_inf g := IsValuedAction.smul_inf (Symmetry.ofLocalPerm g)
  smul_top g := IsValuedAction.smul_top (Symmetry.ofLocalPerm g)
  val_smul g := IsValuedAction.val_smul (Symmetry.ofLocalPerm g)

variable {G} in
theorem smul_filtration (g : LocalPerm) (x : PartitionProfile) :
    g • G.filtration x = G.filtration (g • x) :=
  (G.filtration_smul _ x).symm

theorem step_smul (g : Symmetry) (p : PartitionProfile × ℝ) :
    G.step (g • p.1, p.2) = g • G.step p :=
  congrArg (·.step (-p.2)) (G.filtration_smul g p.1)

theorem dist_truncate_sq_le (x : PartitionProfile) (r : ℝ≥0) :
    dist (G.filtration x) ((G.filtration x).truncate r) ^ 2 ≤
      Real.exp (2 ^ 17 * ‖G.filtration x‖ ^ 2 + 5 - r) :=
  calc _ ≤ 2 ^ 2 * Real.exp (2 ^ 17 * ‖G.filtration x‖ ^ 2 + 2 - r) := by
        grw [RealFiltration.dist_truncate_sq_le _ (G.tail_le x)]
        norm_num
    _ ≤ _ := by
        grw [Real.exp_one_gt_two, Real.exp_one_pow, ← Real.exp_add, Nat.cast_ofNat]
        exact Real.exp_le_exp.2 (by grind)

theorem filtration_zero : G.filtration 0 = 0 := by
  simpa only [_root_.zero_smul, EuclideanCone.zero_smul] using G.filtration_nnreal_smul 0 0

theorem isOpposite_ofCoeffs (ξ) :
    IsOpposite (G.filtration (ofCoeffs ξ)) (G.filtration (ofCoeffs (-ξ))) := by
  rw [IsOpposite, ← G.filtration_ofCoeffs_add, add_neg_cancel, ofCoeffs_zero, G.filtration_zero]

theorem splits_ofCoeffs (ξ η) :
    Splits (G.filtration (ofCoeffs η)) (G.filtration (ofCoeffs (-η)))
      (G.filtration (ofCoeffs ξ)) := by
  refine (G.isOpposite_ofCoeffs η).splits_of_dist_le ?_
  simpa [← G.filtration_ofCoeffs_add, norm_def] using
    dist_coneAdd_right_le (G.filtration (ofCoeffs (ξ + η))) 0 (G.filtration (ofCoeffs (-η)))

theorem isOpposite_block (I) :
    IsOpposite (G.filtration (block 1 I)) (G.filtration (block (-1) I)) :=
  block_neg I ▸ G.isOpposite_ofCoeffs _

theorem eventually_splits_filtration (x : PartitionProfile) : ∀ᶠ I in .atTop,
    Splits (G.filtration (block 1 I)) (G.filtration (block (-1) I)) (G.filtration x) := by
  filter_upwards [x.eventually_exists_eq] with I ⟨g, hg, η, _, eq⟩
  rw [← eq, ← smul_block hg, ← smul_block hg (-1)]
  simpa only [Splits, ← smul_filtration, inner_group_smul, block_neg] using
    G.splits_ofCoeffs η _

theorem bot_mem_range_step : ⊥ ∈ Set.range G.step :=
  ⟨(0, -1), by simp [step, filtration_zero, RealFiltration.step_zero]⟩

theorem top_mem_range_step : ⊤ ∈ Set.range G.step :=
  ⟨(0, 0), by simp [step, filtration_zero, RealFiltration.step_zero]⟩

theorem action_mem_range_step (g : Symmetry) :
    ∀ U ∈ Set.range G.step, g • U ∈ Set.range G.step :=
  Set.forall_mem_range.2 fun p => ⟨_, G.step_smul g p⟩

theorem isClosedUnderMatrices_definableSubspaces :
    G.definableSubspaces.IsClosedUnderMatrices := isClosedUnderMatrices_definableFrom _

variable {G} in
theorem smul_mem_definableSubspaces {S : G.M.Sub ι} (g : LocalPerm)
    (hS : S ∈ G.definableSubspaces ι) : g • S ∈ G.definableSubspaces ι :=
  definableFrom_subset
    ((G.action _).isClosedUnderMatrices_preimage (isClosedUnderMatrices_definableFrom _))
    (fun p => (G.step_smul _ p).subst
      (motive := (· ∈ definableFrom G.step Unit)) (mem_definableFrom _ _)) hS

end GaussianModel
