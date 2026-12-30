import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AbsoluteProL.DescentKummerStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Galois
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.FrobeniusOnConstants

noncomputable section

namespace PadicSections
namespace G

def constantExtensionField (ka K : Type) [Finite ka] [Field K] (l : ℕ) : IntermediateField K (M ka K l) :=
  (ConstantFieldCompositum₃ ka K).comap (M ka K l).val

theorem absGalois_fix : GeometricFixedField := by
  intro l ka K _ _ _ _ _ _ _ y hy
  have : IsGalois K (M ka K l) := ksGalois l ka K
  have hfix : y ∈ IntermediateField.fixedField (constantExtensionField ka K l).fixingSubgroup := by
    intro g
    exact hy g.1 (fun x hx => g.2 ⟨x, hx⟩)
  rw [InfiniteGalois.fixedField_fixingSubgroup] at hfix
  exact hfix

theorem absGalois_root : CompatiblePrimePowerRootsOfUnityExist := by
  intro l ka K _ _ _ _ hl hl0 _
  obtain ⟨z, hz⟩ := ksRoots l ka K hl hl0
  refine ⟨z, fun c => (hz c).1, fun c => (hz c).2, fun c => ?_⟩
  apply mem_constSet_of_pow_prime_pow_eq_one hl hl0 (a := c)
  have := congrArg (fun t : M ka K l => (t : AlgebraicClosure K)) (hz c).1.pow_eq_one
  simpa using this

theorem absGalois_frob : FrobeniusLiftExists := by
  intro l ka K _ _ _ _ _ _ hF
  exact ksCycFrob l ka K (ksGalois l ka K) hF

end G
end PadicSections

end
