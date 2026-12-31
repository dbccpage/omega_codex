import Gln.AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.ConstantValuation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.ValuationExtension

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

theorem isAlgebraic_closure_over_subfield (L : Subfield (Cl K)) (hK : ∀ a : K, algebraMap K (Cl K) a ∈ L) :
    Algebra.IsAlgebraic L (Cl K) := by
  let φ : K →+* L := (algebraMap K (Cl K)).codRestrict L hK
  letI : Algebra K L := φ.toAlgebra
  haveI : IsScalarTower K L (Cl K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact Algebra.IsAlgebraic.tower_top (K := K) L

def PlaceBelowValuation (p : ℕ) (hp : p.Prime) [CharP (Cl K) p] (L : Subfield (Cl K))
    (hL : ClosureConstantField (K := K) p ≤ L) [Algebra.IsAlgebraic L (Cl K)]
    (w : ValuationSubring (Cl K)) (hw : w ≠ ⊤) :
    letI := SubfieldInclusionAlgebra hL
    B.HPlace (ClosureConstantField (K := K) p) L :=
  letI := SubfieldInclusionAlgebra hL
  ⟨w.comap (algebraMap L (Cl K)), fun c => mem_valuationSubring_of_mem_closureConstantField hp w c.2,
    fun h => hw (ptAvgVal_top w h)⟩

theorem placeBelowValuation_val (p : ℕ) (hp : p.Prime) [CharP (Cl K) p] (L : Subfield (Cl K))
    (hL : ClosureConstantField (K := K) p ≤ L) [Algebra.IsAlgebraic L (Cl K)]
    (w : ValuationSubring (Cl K)) (hw : w ≠ ⊤) :
    letI := SubfieldInclusionAlgebra hL
    w.comap (algebraMap L (Cl K)) = (PlaceBelowValuation p hp L hL w hw).1 := rfl

end G
end PadicSections

end
