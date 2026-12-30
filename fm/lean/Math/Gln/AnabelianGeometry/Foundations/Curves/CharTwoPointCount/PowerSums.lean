import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoPointCount.RootSums
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.PartitionStatement

noncomputable section

open Polynomial

namespace PadicSections
namespace G

theorem kloostermanPrimeSum_of_rootPartition (hPart : FrobeniusRootPartition) : KloostermanPrimeSumFormula := by
  intro F _ _ _ _ ψ χ hψ hχ t _ m hm
  obtain ⟨h0, hadd, -, -⟩ := hψ
  obtain ⟨c0, c1, cmul, -⟩ := hχ
  unfold KloostermanSumExtension EffectiveDivisorNewtonIdentity.powSum
  rw [hPart F (AlgebraicClosure ℚ) _ m hm]
  refine finsum_mem_congr rfl (fun P hP => ?_)
  exact (KloostermanRootSum.roots_sum h0 hadd c0 c1 cmul t m hm P hP).symm

end G
end PadicSections
