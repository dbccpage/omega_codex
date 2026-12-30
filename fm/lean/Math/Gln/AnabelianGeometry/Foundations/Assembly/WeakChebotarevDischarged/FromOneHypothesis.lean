import Gln.AnabelianGeometry.Foundations.Assembly.WeakChebotarevDischarged.FromThreeHypotheses
import Gln.AnabelianGeometry.Foundations.Assembly.PlacesAndCharacters.Part01
import Gln.AnabelianGeometry.Foundations.Assembly.PlacesAndCharacters.Part02
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldHomomorphisms.Local

namespace PadicSections
namespace G

theorem plC_or_degC_weakChebotarev_discharged (h : ChebotarevFiniteFieldSplit.ChebotarevTwoPoints) :
    LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
    ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
    ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
      B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → HE.HasStableValuationRing D ∨ HE.DegreeCondition p l D :=
  e0_noCheb_of_open (blockM_of_cheb h) blockT_holds local_block_holds

end G
end PadicSections
