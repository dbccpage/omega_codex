import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.Membership
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.LevelSets
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem netMapDegreeZero_holds₂ : PadicSections.G.NetMapDegreeZero₂ := by
  intro p l n k F k' F' _ _ _ _ _ _ be mp y Z B₀ g W N φ hI s
  have hT : TIn p l n be mp := hI.2.2.2.2.2.2.2.2.1
  unfold E3t
  split
  · rename_i h
    set x : WGa k F n := ⟨(h.choose, 0), _⟩ with hx
    obtain ⟨D', hD'⟩ := QuotientAddGroup.mk_surjective (mp x)
    have hW := hT.2.1 x D' hD'.symm
    exact (AddSubgroup.mem_map).2 ⟨D', hW.1, hD'⟩
  · exact (DegreeZeroClasses₂ k' F').zero_mem

end G
end PadicSections

end
