import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.EtaleExtension
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusDecomposition.FrobeniusLift
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusDecomposition.IteratedBasis
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusDecomposition.DecompositionLift

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusDecompositionMain

open Polynomial

theorem frobeniusDecomposition_holds : PadicSections.G.StableImageTrace.EtaleExtensionFrobeniusDecomposition := by
  intro A0 _ p f _ hp hf hnil D hsi F hF hu
  obtain ⟨si', hof, hθ⟩ := PadicSections.G.UnitLiftingQuotient.lift_exists A0 p f hp hnil D.si hsi F hu
  have hb := fun n => PadicSections.G.IteratedBasis.basis_iter A0 p f hp hnil D.si F hF hu si' hof hθ n
  refine ⟨si', hof, hθ, ?_, hb⟩
  let e0 := Module.Basis.mk (hb 0).1 (hb 0).2.ge
  let e1 := Module.Basis.mk (hb 1).1 (hb 1).2.ge
  have hσ : ∀ a, si' (algebraMap A0 (AdjoinRoot F) a) = algebraMap A0 (AdjoinRoot F) (D.si a) := by
    intro a; rw [AdjoinRoot.algebraMap_eq]; exact hof a
  have he : ∀ l, e1 l = si' (e0 l) := by
    intro l; simp [e0, e1]
  have := PadicSections.G.DecompositionLift.dec_lift (p ^ f) F.natDegree D.si D.y D.dec si' hσ e0 e1 he
  simpa [AdjoinRoot.algebraMap_eq] using this

end FrobeniusDecompositionMain
end G
end PadicSections
