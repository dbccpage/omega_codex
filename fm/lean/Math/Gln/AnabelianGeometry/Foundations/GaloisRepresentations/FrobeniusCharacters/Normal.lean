import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.ConjugationStable

noncomputable section

namespace PadicSections
namespace G

open HE

theorem conj_mem_GLa (p l : ℕ) (_hp : p.Prime) (_hl : l.Prime) (_hpl : p ≠ l) (ka K : Type) [Field ka]
    [Finite ka] [CharP ka p] [Field K] [Algebra ka K] (_hK : B.IsFunField ka K) (D : Datum K)
    (hR : DensityEvaluationRootConditions p l D) :
    ∀ m b, ∀ s : GK K, ∀ g ∈ GLa l D m b, s * g * s⁻¹ ∈ GLa l D m b :=
  fun m b s g hg => conj_mem_GLa_of_omAx hR.2.1 m b s g hg

end G
end PadicSections
