import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Profile.Copies
import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.GeneratedHom
import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.FiltrationMean

open RankModule ValuedModule MetricLattice Discrete Discrete.PartitionProfile
open scoped NNReal CatZeroCone

noncomputable section

variable (K : Type) [Field K]

structure GaussianModel where
  M : RankModule K
  action : M.Action Symmetry
  filtration : PartitionProfile → M.Filtration
  filtration_smul : ∀ (g : Symmetry) (x : PartitionProfile),
    filtration (g • x) = (action g).mapFiltration (filtration x)
  filtration_nnreal_smul : ∀ (c : ℝ≥0) (x : PartitionProfile), filtration (c • x) = c • filtration x
  filtration_ofCoeffs_add ξ η : filtration (ofCoeffs (ξ + η)) =
    filtration (ofCoeffs ξ) ∔ filtration (ofCoeffs η)
  tail_le x r : |layerCakeIntegrand val (filtration x).step r| ≤
    Real.exp (2 ^ 17 * ‖filtration x‖ ^ 2 + 2 - |r|)

namespace GaussianModel

variable {K} (G : GaussianModel K)

def step (p : PartitionProfile × ℝ) : G.M.Sub Unit := (G.filtration p.1).step (-p.2)

def definableSubspaces : G.M.SubspaceFamily := definableFrom G.step

class IsGenerated : Prop where
  dense ι [Fintype ι] : Dense (G.definableSubspaces ι)

class IsVarianceNormalized : Prop where
  norm_sq_eq : ‖G.filtration (block 1 {(2, 0)})‖ ^ 2 = Real.log 2

def dilate (c : ℝ≥0) : GaussianModel K where
  __ := G
  filtration x := G.filtration (c • x)
  filtration_smul g x := by rw [← smul_comm, G.filtration_smul]
  filtration_nnreal_smul a x := by rw [smul_comm, G.filtration_nnreal_smul]
  filtration_ofCoeffs_add ξ η := by simp only [← ofCoeffs_smul, smul_add, G.filtration_ofCoeffs_add]
  tail_le _ := G.tail_le _

theorem range_step_dilate (c : ℝ≥0) [NeZero c] : Set.range (G.dilate c).step = Set.range G.step :=
  ((MulAction.surjective₀ (NeZero.ne c)).prodMap Function.surjective_id).range_comp G.step

instance (c : ℝ≥0) [NeZero c] [h : G.IsGenerated] : (G.dilate c).IsGenerated where
  dense ι _ :=
    (h.dense ι).mono <| definableFrom_subset (isClosedUnderMatrices_definableFrom _) fun p =>
    Set.range_subset_iff.2 (mem_definableFrom _) ((G.range_step_dilate c).ge ⟨p, rfl⟩)

end GaussianModel
