import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Gluing

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation SpecialisationDatum ReductionCompatibility₂ HR

def TripodSpecialisationDatum : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (l p : ℕ), l.Prime → p.Prime → p ≠ l →
  ∀ (u : ValuationSubring (HE.Cl K)), Good p l u (GenusZeroFrobeniusCriterion.a3 K) →
  ∀ (D : Dat l (GenusZeroFrobeniusCriterion.a3 K) u)
    (hR : ∀ m, ∃ y : MarkedLineTower l (abar u (GenusZeroFrobeniusCriterion.a3 K)),
      (y : AlgebraicClosure (RatFunc (ClosureResidueField u))) = D.j m),
  (∀ w, Fin0.IsGaussExtensionOver l u w ↔ w = D.w) ∧
  (∀ V : ValuationSubring (Fin0.TM K l), V ≤ D.w →
    ∃ Wb : ValuationSubring (MarkedLineTower l (abar u (GenusZeroFrobeniusCriterion.a3 K))),
      ∀ m (hm : m ∈ D.w), m ∈ V ↔ jE D hR (IsLocalRing.residue D.w ⟨m, hm⟩) ∈ Wb) ∧
  (∀ Wb : ValuationSubring (MarkedLineTower l (abar u (GenusZeroFrobeniusCriterion.a3 K))),
    ∃ V : ValuationSubring (Fin0.TM K l), V ≤ D.w ∧
      ∀ m (hm : m ∈ D.w), m ∈ V ↔ jE D hR (IsLocalRing.residue D.w ⟨m, hm⟩) ∈ Wb) ∧
  (∀ V x, Fin0.IsOverResiduePoint l u V x → V ≤ D.w) ∧
  (∀ (V : ValuationSubring (Fin0.TM K l)) (Wb : ValuationSubring (MarkedLineTower l (abar u (GenusZeroFrobeniusCriterion.a3 K)))),
    V ≤ D.w →
    (∀ m (hm : m ∈ D.w), m ∈ V ↔ jE D hR (IsLocalRing.residue D.w ⟨m, hm⟩) ∈ Wb) →
    ∀ (x : HE.Cl K) (hx : x ∈ u),
      (Fin0.IsOverResiduePoint l u V x ↔
        (u.valuation x = 1 ∧ u.valuation (1 - x) = 1 ∧
          (∀ c : ClosureResidueField u, cM l (abar u (GenusZeroFrobeniusCriterion.a3 K)) c ∈ Wb) ∧
          Wb.valuation (tM l (abar u (GenusZeroFrobeniusCriterion.a3 K)) - cM l (abar u (GenusZeroFrobeniusCriterion.a3 K)) (res u x hx)) < 1))) ∧
  (∀ (gh : MarkedLineTower l (GenusZeroFrobeniusCriterion.a3 K) ≃+* MarkedLineTower l (GenusZeroFrobeniusCriterion.a3 K)) (hk : ∀ y, gh y ∈ D.w ↔ y ∈ D.w)
    (V : ValuationSubring (Fin0.TM K l)) (Wb : ValuationSubring (MarkedLineTower l (abar u (GenusZeroFrobeniusCriterion.a3 K)))),
    V ≤ D.w →
    (∀ m (hm : m ∈ D.w), m ∈ V ↔ jE D hR (IsLocalRing.residue D.w ⟨m, hm⟩) ∈ Wb) →
    ((∀ y, gh y ∈ V ↔ y ∈ V) ↔ (∀ z, phR D hR gh hk z ∈ Wb ↔ z ∈ Wb)))

end G
end PadicSections
