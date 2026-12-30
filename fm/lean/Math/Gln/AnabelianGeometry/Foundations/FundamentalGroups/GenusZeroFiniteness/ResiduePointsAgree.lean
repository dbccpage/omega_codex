import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Gluing

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation SpecialisationDatum

def ResiduePointUnique : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (l p : ℕ), l.Prime → l ≠ 2 → p.Prime → p ≠ l →
  ∀ (u : ValuationSubring (HE.Cl K)), Good p l u (GenusZeroFrobeniusCriterion.a3 K) → Nonempty (Dat l (GenusZeroFrobeniusCriterion.a3 K) u) →
  ∀ (e : Fin0.TripodPairGroup K l), HE.Fr p (Fin0.Tpi K l e) u 1 →
  ∀ (V V' : ValuationSubring (Fin0.TM K l)) (x x' : HE.Cl K),
    Fin0.IsOverResiduePoint l u V x → Fin0.IsOverResiduePoint l u V' x' → Fin0.PreservesValuationSubring e V → Fin0.PreservesValuationSubring e V' →
    u.valuation (x - x') < 1) ∧
  (∀ (K : Type) [Field K] [NumberField K] (l : ℕ) (u : ValuationSubring (HE.Cl K))
    (V : ValuationSubring (Fin0.TM K l)) (x : HE.Cl K) (f : Fin0.TripodPairGroup K l),
    f ∈ (Fin0.Tpi K l).ker → Fin0.IsOverResiduePoint l u V x → Fin0.IsOverResiduePoint l u (V.comap f.1.2.toRingHom) x)

end G
end PadicSections
