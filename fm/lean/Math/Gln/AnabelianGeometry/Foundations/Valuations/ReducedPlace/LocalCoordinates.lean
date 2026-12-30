import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.ProperIdeal

noncomputable section

namespace PadicSections
namespace G
namespace ReducedPlaceLocalCoordinates

open B GenusZeroSpecialisation HR SpecialisationDatum TowerPlacesOverLinePoints IntegralPolynomialReduction PolynomialValueCongruence CompositeRingCongruentToConstant NumeratorInMaximalIdeal
  IntegralValuedSubring MoebiusPointInjective ReducedPlaceImageRing ReducedPlaceIdealProper

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem ps_t (D : Dat l a u) :
    ps D ⟨tM l a, towerCoordinate_mem_valuationRing D⟩ = algebraMap (RatFunc (ClosureResidueField u)) _ RatFunc.X := D.jT (towerCoordinate_mem_valuationRing D)

theorem ps_c (D : Dat l a u) (c : HE.Cl K) (hc : c ∈ u) :
    ps D ⟨cM l a c, cM_mem D c hc⟩ = algebraMap (RatFunc (ClosureResidueField u)) _ (algebraMap (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (res u c hc)) :=
  D.jC c hc (cM_mem D c hc)

theorem coe_t : ((tM l (abar u a) : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u))) =
    algebraMap (RatFunc (ClosureResidueField u)) _ RatFunc.X := rfl

theorem coe_c (c : ClosureResidueField u) : ((cM l (abar u a) c : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u))) =
    algebraMap (RatFunc (ClosureResidueField u)) _ (algebraMap (ClosureResidueField u) (RatFunc (ClosureResidueField u)) c) := rfl

theorem cst (D : Dat l a u) (i : Fin n) (c : ClosureResidueField u) :
    ∃ x, ∃ hx : x ∈ ResidueDiscSubring D i, ((cM l (abar u a) c : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u))) =
      ps D ⟨x, hx.1⟩ := by
  obtain ⟨c', rfl⟩ := IsLocalRing.residue_surjective c
  refine ⟨cM l a c'.1, ⟨cM_mem D c'.1 c'.2, fun W' be _ _ => ⟨c'.1, (u.valuation_le_one_iff _).2 c'.2, ?_⟩⟩, ?_⟩
  · rw [constantHom_apply₃, sub_self, Valuation.map_zero]; exact zero_lt_one
  · rw [coe_c, ps_c D c'.1 c'.2]; rfl

theorem exists_ps_eq_tM_sub_cM (D : Dat l a u) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (hW : Over l a (a i) W) (ab : ClosureResidueField u) (hab : abar u a i = some ab) :
    ∃ x, ∃ hx : x ∈ ResidueDiscSubring D i, congruentToMaximalConstant W.1 (cH l a) u x ∧
      (((tM l (abar u a) - cM l (abar u a) ab : MarkedLineTower l (abar u a))) : AlgebraicClosure (RatFunc (ClosureResidueField u))) =
        ps D ⟨x, hx.1⟩ := by
  have hr : redPt u (a i) = some ab := hab
  cases hai : a i with
  | none => rw [hai] at hr; exact absurd hr (by simp [redPt])
  | some c =>
    rw [hai] at hr
    by_cases hc : c ∈ u
    · rw [redSome u c hc] at hr
      have hab' : abar u a i = some (res u c hc) := by rw [hab, ← hr]
      have hx0 : tM l a - cM l a c ∈ ResidueDiscSubring D i :=
        ⟨D.w.sub_mem (towerCoordinate_mem_valuationRing D) (cM_mem D c hc), fun W' be hbe hred =>
          wu_of_congruentToMaximalConstant (congruentToMaximalConstant_tM_sub_cM W' be hbe c hc (hred.trans hab'))⟩
      refine ⟨_, hx0, congruentToMaximalConstant_tM_sub_cM W (a i) hW c hc hab', ?_⟩
      have e2 : (⟨tM l a - cM l a c, hx0.1⟩ : D.w) = ⟨tM l a, towerCoordinate_mem_valuationRing D⟩ - ⟨cM l a c, cM_mem D c hc⟩ :=
        Subtype.ext rfl
      rw [e2, map_sub, ps_t, ps_c D c hc, ← Option.some_inj.1 hr]
      rfl
    · rw [redNot u c hc] at hr; exact absurd hr (by simp)

theorem exists_mem_Bs_ps_eq_inv_tM (D : Dat l a u) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (hW : Over l a (a i) W) (hab : abar u a i = none) :
    ∃ x, ∃ hx : x ∈ ResidueDiscSubring D i, congruentToMaximalConstant W.1 (cH l a) u x ∧
      ((((tM l (abar u a))⁻¹ : MarkedLineTower l (abar u a))) : AlgebraicClosure (RatFunc (ClosureResidueField u))) =
        ps D ⟨x, hx.1⟩ := by
  have hj : D.j (IsLocalRing.residue D.w ⟨tM l a, towerCoordinate_mem_valuationRing D⟩) ≠ 0 := by
    rw [D.jT (towerCoordinate_mem_valuationRing D)]
    exact (_root_.map_ne_zero _).2 RatFunc.X_ne_zero
  obtain ⟨hmem, hjinv⟩ := CompatibleLocalCoordinates.inv_mem D (tM l a) (towerCoordinate_mem_valuationRing D) hj
  have hx0 : (tM l a)⁻¹ ∈ ResidueDiscSubring D i :=
    ⟨hmem, fun W' be hbe hred => wu_of_congruentToMaximalConstant (congruentToMaximalConstant_tM_inv W' be hbe (hred.trans hab))⟩
  refine ⟨_, hx0, congruentToMaximalConstant_tM_inv W (a i) hW hab, ?_⟩
  change _ = D.j (IsLocalRing.residue D.w ⟨(tM l a)⁻¹, hmem⟩)
  rw [hjinv, D.jT (towerCoordinate_mem_valuationRing D), IntermediateField.coe_inv]
  rfl

end ReducedPlaceLocalCoordinates
end G
end PadicSections
