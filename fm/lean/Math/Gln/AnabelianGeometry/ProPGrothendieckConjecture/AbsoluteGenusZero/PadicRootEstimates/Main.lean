import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PadicRootEstimates.Assembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PadicRootEstimates.ValueGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PadicRootEstimates.Conjugates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PadicRootEstimates.NormProfile
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PadicRootEstimates.UnitNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PadicRootEstimates.RootNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PadicRootEstimates.EvaluationDegree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PadicRootEstimates.DistinctRoots

namespace ProPGrothendieck.AbsoluteGenusZero
theorem wd_holds : SimpleZeroOrbit := wd_of (tameInertiaSeparatesConjugates_of_valueGroup radicalFieldValueGroup_holds) zerosOnCircleAboutOne_holds ratioDistanceFromOne_holds rootOfUnityExponentChoice_holds logarithmicFormZeroCount_holds polesAndResidues_holds

theorem wd_member : ∃ (L : IntermediateField ℚ_[3] (PadicAlgCl 3)) (_ : FiniteDimensional ℚ_[3] L) (t : PadicAlgCl 3) (t₀ : ℤ),
    (3 : ℕ) ≠ 2 ∧ t ∈ L ∧ (∃ ζ ∈ L, IsPrimitiveRoot ζ 3) ∧ ‖t - t₀‖ < 1 ∧ ¬ ((3 : ℕ) : ℤ) ∣ t₀ * (t₀ - 1) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl 3) 3
  refine ⟨IntermediateField.adjoin ℚ_[3] {ζ}, IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ),
    ((2 : ℤ) : PadicAlgCl 3), 2, by decide, intCast_mem _ _, ⟨ζ, IntermediateField.mem_adjoin_simple_self _ _, hζ⟩, by simp, by decide⟩
end ProPGrothendieck.AbsoluteGenusZero
