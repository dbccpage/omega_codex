import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.ContactClosedConstants
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.AlmostAllPlacesStatement

noncomputable section

namespace PadicSections
namespace V

open B

def PadicEmbeddingResidueAlgClosed : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (q : ℕ) [Fact q.Prime]
    (j : AlgebraicClosure L →+* PadicAlgCl q) (O : ValuationSubring (AlgebraicClosure L)),
    IsClosureValuationRingOfEmbedding j O → ClosedRk1 (AlgebraicClosure L) O

theorem TowRedPt_redPt (hRP : Api_RedPlace5.{0}) (hC : PadicEmbeddingResidueAlgClosed) :
    DegreeOnePlaceReducesUniquely := by
  intro L FL F _ _ _ _ _ _ q hq j O Fb _ _ G hG
  obtain ⟨hO, ⟨x, hx⟩, -, -⟩ := hG
  have hc := hC L q j O hO
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hc.2.2.2.1
  exact hRP (AlgebraicClosure L) O F Fb hc inferInstance G (noDefect_of_by G hx)

end V
end PadicSections
