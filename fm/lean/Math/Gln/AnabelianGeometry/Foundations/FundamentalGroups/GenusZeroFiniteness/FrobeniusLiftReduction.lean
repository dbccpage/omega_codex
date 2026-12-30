import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.ResiduePointTransfer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Gluing
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.TowerIsomorphism

noncomputable section

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation SpecialisationDatum ReductionCompatibility₂

attribute [local instance] HR.isTopologicalGroup_towerAutPairGroup

def SpecialisationInverseMarking : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (l p : ℕ), l.Prime →
  ∀ (u : ValuationSubring (HE.Cl K)), Good p l u (GenusZeroFrobeniusCriterion.a3 K) →
  ∀ (D : Dat l (GenusZeroFrobeniusCriterion.a3 K) u)
    (hR : ∀ m, ∃ y : MarkedLineTower l (abar u (GenusZeroFrobeniusCriterion.a3 K)), (y : AlgebraicClosure (RatFunc (ClosureResidueField u))) = D.j m)
    (c : Fin 3 → (Fin0.Tpi K l).ker), CuspsGenerateInertia l (GenusZeroFrobeniusCriterion.a3 K) c →
  ∃ al0 : MarkedLineGaloisGroup l (abar u (GenusZeroFrobeniusCriterion.a3 K)) ≃ₜ* (Fin0.Tpi K l).ker,
    Mark (Fin0.Tpi K l).ker c l (abar u (GenusZeroFrobeniusCriterion.a3 K)) al0 ∧
    ∀ e : Fin0.TripodPairGroup K l, HE.Fr p (Fin0.Tpi K l e) u 1 →
      ∃ hk : (∀ x, e.1.2 x ∈ D.w ↔ x ∈ D.w),
        FixesLineCoordinate l (abar u (GenusZeroFrobeniusCriterion.a3 K)) (phR D hR e.1.2 hk) ∧
        ActsAsPowOnConstants l (abar u (GenusZeroFrobeniusCriterion.a3 K)) (p ^ 1) (phR D hR e.1.2 hk) ∧
        Rel (Fin0.Tpi K l).ker l (abar u (GenusZeroFrobeniusCriterion.a3 K)) (phR D hR e.1.2 hk) al0 e

def MatchMovesNoncuspidalPlace : Prop :=
  CurveSolutionUniqueness.InnerFormTowerIsomorphism → ∀ (p l Q : ℕ) (k : Type) [Field k] (b : Fin 3 → Option k), p.Prime → l ≠ p →
  CharP k p → PtNorm b →
  ∀ (ph ps : MarkedLineTower l b ≃+* MarkedLineTower l b) (be : MarkedLineGaloisGroup l b ≃ₜ* MarkedLineGaloisGroup l b), FixesLineCoordinate l b ph → FixesLineCoordinate l b ps →
    twMatch (ptS b) (ptS b) Q ph ps be →
  ∀ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b),
    ¬ twOverSet k (RatFunc k) (ptS b) _ W.1 → (∀ x, ph x ∈ W.1 ↔ x ∈ W.1) →
  ∃ W' : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b),
    ¬ twOverSet k (RatFunc k) (ptS b) _ W'.1 ∧ ∀ x, ps x ∈ W'.1 ↔ x ∈ W'.1

def ResidueOfTripodPoint : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (l p : ℕ), l.Prime →
  ∀ (u : ValuationSubring (HE.Cl K)), Good p l u (GenusZeroFrobeniusCriterion.a3 K) →
  ∀ W : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u (GenusZeroFrobeniusCriterion.a3 K))),
    ¬ twOverSet (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (ptS (abar u (GenusZeroFrobeniusCriterion.a3 K))) _ W.1 →
  (∀ c : ClosureResidueField u, cM l (abar u (GenusZeroFrobeniusCriterion.a3 K)) c ∈ W.1) ∧
  ∃ (x : HE.Cl K) (hx : x ∈ u), u.valuation x = 1 ∧ u.valuation (1 - x) = 1 ∧
    W.1.valuation (tM l (abar u (GenusZeroFrobeniusCriterion.a3 K)) - cM l (abar u (GenusZeroFrobeniusCriterion.a3 K)) (res u x hx)) < 1

end G
end PadicSections
