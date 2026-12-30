import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.HyperbolicCurves

noncomputable section

namespace PadicSections
namespace G

open B

def ConstExtGenusGe : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (g g' : ℤ),
    IsFunField ka K → IsGenus ka K g →
    (letI := constantExtensionAlgebra ka K; IsGenus (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) g') → g ≤ g'

def ConstExtPlacesCard : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (S : Finset (HPlace ka K)),
    IsFunField ka K →
    (letI := constantExtensionAlgebra ka K; (constantExtensionPlacesOver ka K S).Finite ∧ ((constantExtensionPlacesOver ka K S).ncard : ℤ) = hcDegS S)

theorem global_hypS (hG : ConstExtGenusGe) (hP : ConstExtPlacesCard) (ka K : Type) [Field ka] [Finite ka]
    [Field K] [Algebra ka K] (S : Finset (HPlace ka K)) (g : ℤ) (hK : IsFunField ka K)
    (hg : IsGenus ka K g) (hS : 0 < 2 * g - 2 + hcDegS S) :
    letI := constantExtensionAlgebra ka K
    twHypS (constantExtensionPlacesOver ka K S) := by
  letI := constantExtensionAlgebra ka K
  obtain ⟨hf, hn⟩ := hP ka K S hK
  refine ⟨hf, fun g' hg' => ?_⟩
  have := hG ka K g g' hK hg hg'
  rw [hn]
  omega

end G
end PadicSections

end
