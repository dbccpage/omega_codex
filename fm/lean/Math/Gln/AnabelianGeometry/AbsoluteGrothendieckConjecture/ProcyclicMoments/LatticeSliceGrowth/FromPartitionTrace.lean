import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.LatticeSumSplitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.Cells
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.HigherOrderGrowth

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem of_pc1 (hW : WeightedBoundLemma p) (hT : AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums.ScalarOrbitSumBound p) (h1 : SliceOrbitPartitionTrace p) : LatticePass p :=
  latticePass_of_slice_bounds hW hT h1 lattice_sum_splitting sliceBoundHigherOrder_holds sliceBoundOrderOne_holds

theorem cell_mass_eq_zero_of_partitionTrace (hT : AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums.ScalarOrbitSumBound p) (h1 : SliceOrbitPartitionTrace p) :
    ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (Ψ : Module.End ℤ_[p] (Lat p ι))
      (s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (k C₀ : ℕ), LatticePassData p μ Ψ s s'' k C₀ →
      ∀ x f, IsInd p f (FormCongruentOneSet p s k ∩ cell p 1 x) → OrdOn p μ (FormCongruentOneSet p s k) 1 → μ f = 0 :=
  cell_mass_eq_zero_of_ordOn_one hT h1 lattice_sum_splitting sliceBoundOrderOne_holds

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
