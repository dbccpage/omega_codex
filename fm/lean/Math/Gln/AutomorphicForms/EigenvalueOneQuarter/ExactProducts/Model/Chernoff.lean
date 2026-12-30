import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Main

open ValuedModule RankModule MetricLattice Filter Topology MeasureTheory Discrete Gaussian
open scoped NNReal CatZeroCone

noncomputable section

namespace ExactProducts

structure PreModel (K : Type) [Field K] where
  M : RankModule K
  action : M.Action PartitionProfile.Symmetry
  filtration : PartitionProfile → M.Filtration
  filtration_smul : ∀ (g : PartitionProfile.Symmetry) (x : PartitionProfile),
    filtration (g • x) = (action g).mapFiltration (filtration x)
  filtration_nnreal_smul : ∀ (c : ℝ≥0) (x : PartitionProfile), filtration (c • x) = c • filtration x
  filtration_ofCoeffs_add ξ η : filtration (.ofCoeffs (ξ + η)) =
    filtration (.ofCoeffs ξ) ∔ filtration (.ofCoeffs η)
  exists_tail_le x : ∃ C, ∀ r, |layerCakeIntegrand val (filtration x).step r| ≤ Real.exp (C - |r|)

def PreModel.Independent {K : Type} [Field K] (G : PreModel K) : Prop :=
  ∀ x y a b, val ((G.filtration (PartitionProfile.Symmetry.copy 0 • x)).step a ⊓
      (G.filtration (PartitionProfile.Symmetry.copy 1 • y)).step b) =
    val ((G.filtration x).step a) * val ((G.filtration y).step b)

end ExactProducts
