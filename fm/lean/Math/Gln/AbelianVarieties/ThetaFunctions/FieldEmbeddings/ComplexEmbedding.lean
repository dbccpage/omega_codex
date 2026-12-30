import Gln.AbelianVarieties.ThetaFunctions.Assembly.Lemmas
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.AlgebraicMapDefs
import Gln.AbelianVarieties.ThetaFunctions.Exponential.DifferentialsBaseChange
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.CountableSubfield
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.FixedElements
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.ComplexAutomorphisms

namespace AnalyticThetaSeries.K

open MvPolynomial
variable {A ι κ : Type} [CommRing A]

theorem exists_embed {F Ω : Type} [Field F] [Countable F] [Field Ω] [IsAlgClosed Ω]
    (i : F →+* ℂ) (e : F →+* Ω) {X : Set Ω} (hX : X.Countable) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (e' : F →+* L) (f : L →+* Ω) (g : L →+* ℂ),
      f.comp e' = e ∧ g.comp e' = i ∧ X ⊆ f.range := by
  exact exists_algClosed_subfield_embedding_complex i e hX

end AnalyticThetaSeries.K
