import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.FromPartitionTrace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.PartitionTraceBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.OrbitSums.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.Main

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem latticePass_of_scalarOrbitSumBound (hW : WeightedBoundLemma p) (hT : AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums.ScalarOrbitSumBound p) : LatticePass p :=
  of_pc1 hW hT (pc1 (p := p))

theorem mass_eq_zero_of_ordOn_one :
    ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (Ψ : Module.End ℤ_[p] (Lat p ι))
      (s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (k C₀ : ℕ), LatticePassData p μ Ψ s s'' k C₀ →
      ∀ x f, IsInd p f (FormCongruentOneSet p s k ∩ cell p 1 x) → OrdOn p μ (FormCongruentOneSet p s k) 1 → μ f = 0 :=
  cell_mass_eq_zero_of_partitionTrace (AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums.scalarOrbitSumBound_holds (p := p)) (pc1 (p := p))

theorem latticePass_holds : LatticePass p :=
  latticePass_of_scalarOrbitSumBound (AbsoluteGrothendieck.ScaledProcyclicMoments.W.w_main (p := p)) (AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums.scalarOrbitSumBound_holds (p := p))

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
