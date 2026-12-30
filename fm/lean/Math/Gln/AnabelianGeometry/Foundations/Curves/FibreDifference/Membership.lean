import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.DegreeZeroMembership
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.ClosedSetData
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.GeometricStatements
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.RelationKey
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FiniteValuesStatement
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.LevelSets
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.FamilyStatement
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.ClosedSetData

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem movingClassDegreeZero_holds₂ : PadicSections.G.MovingClassDegreeZero₂ := by
  intro p l n k F k' F' _ _ _ _ _ _ be mp y Z B₀ g W N φ hI K₁ _ _ hK N₁ m y₀ Y z W₁ ph cr bad hV hRl
    K₁' _ _ hK' N₁' m' Y' z' W₁' ph' cr' bad' hV' c₀' hc0 X₀ hX₀ ι _ Dr hDr P T
  have hT : TIn p l n be mp := hI.2.2.2.2.2.2.2.2.1
  unfold MovingDivisorTorsionImage
  split
  · rename_i h
    obtain ⟨D', hD'⟩ := QuotientAddGroup.mk_surjective (mp (X₀ + ⟨_, h⟩))
    have hW := hT.2.1 (X₀ + ⟨_, h⟩) D' hD'.symm
    exact (AddSubgroup.mem_map).2 ⟨D', hW.1, hD'⟩
  · exact (DegreeZeroClasses₂ k' F').zero_mem

end G
end PadicSections

end
