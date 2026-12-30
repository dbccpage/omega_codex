import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.InverseValue
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.ChainLift

noncomputable section

namespace PadicSections
namespace G
namespace ReducedPlaceStableValue

open B GenusZeroSpecialisation HR SpecialisationDatum MoebiusChainField TowerPlacesOverLinePoints IntegralPolynomialReduction PolynomialValueCongruence CompositeRingCongruentToConstant NumeratorInMaximalIdeal
  IntegralValuedSubring MoebiusPointInjective ReducedPlaceImageRing ReducedPlaceLocalCoordinates ReducedPlaceExistence ReciprocalCoordinateValue

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem cst_B (D : Dat l a u) (i : Fin n) (c : HE.Cl K) (hc : c ∈ u) : cM l a c ∈ ResidueDiscSubring D i :=
  ⟨cM_mem D c hc, fun _ _ _ _ => ⟨c, (u.valuation_le_one_iff _).2 hc, by
    rw [constantHom_apply₃, sub_self, Valuation.map_zero]; exact zero_lt_one⟩⟩

theorem ps_sub (D : Dat l a u) (x y : MarkedLineTower l a) (hx : x ∈ D.w) (hy : y ∈ D.w) :
    ps D ⟨x - y, D.w.sub_mem hx hy⟩ = ps D ⟨x, hx⟩ - ps D ⟨y, hy⟩ := by
  rw [show (⟨x - y, D.w.sub_mem hx hy⟩ : D.w) = ⟨x, hx⟩ - ⟨y, hy⟩ from Subtype.ext rfl, map_sub]

theorem coe_sub_c (yb : MarkedLineTower l (abar u a)) (c : ClosureResidueField u) :
    ((yb - cM l (abar u a) c : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u))) =
      (yb : AlgebraicClosure (RatFunc (ClosureResidueField u))) -
        algebraMap (RatFunc (ClosureResidueField u)) _ (algebraMap (ClosureResidueField u) (RatFunc (ClosureResidueField u)) c) := by
  rw [AddSubgroupClass.coe_sub, coe_c]

theorem val_at (D : Dat l a u) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (Wb : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u a)))
    (hWbk : ∀ (x : MarkedLineTower l a) (hx : x ∈ ResidueDiscSubring D i), congruentToMaximalConstant W.1 (cH l a) u x → ∀ yb : MarkedLineTower l (abar u a),
        (yb : AlgebraicClosure (RatFunc (ClosureResidueField u))) = ps D ⟨x, hx.1⟩ → Wb.1.valuation yb < 1)
    (t : MarkedLineTower l a) (ht : t ∈ ResidueDiscSubring D i) (c0 : HE.Cl K) (hc0 : c0 ∈ u)
    (hv : W.1.valuation (t - cH l a c0) < 1) (yb : MarkedLineTower l (abar u a))
    (hyb : (yb : AlgebraicClosure (RatFunc (ClosureResidueField u))) = ps D ⟨t, ht.1⟩) :
    Wb.1.valuation (yb - cM l (abar u a) (res u c0 hc0)) < 1 := by
  have hB : t - cM l a c0 ∈ ResidueDiscSubring D i := (ResidueDiscSubring D i).sub_mem ht (cst_B D i c0 hc0)
  refine hWbk _ hB ⟨0, by rw [Valuation.map_zero]; exact zero_lt_one, ?_⟩ _ ?_
  · rw [map_zero, sub_zero]; exact hv
  · have e : ps D ⟨t - cM l a c0, hB.1⟩ = ps D ⟨t, ht.1⟩ - ps D ⟨cM l a c0, cM_mem D c0 hc0⟩ :=
      ps_sub D t _ ht.1 (cM_mem D c0 hc0)
    rw [coe_sub_c, hyb, e, ps_c D c0 hc0]

end ReducedPlaceStableValue
end G
end PadicSections

namespace PadicSections
namespace G
namespace ReducedPlaceStableValue

open B GenusZeroSpecialisation HR SpecialisationDatum MoebiusChainField TowerPlacesOverLinePoints IntegralPolynomialReduction PolynomialValueCongruence CompositeRingCongruentToConstant NumeratorInMaximalIdeal
  IntegralValuedSubring MoebiusPointInjective ReducedPlaceImageRing ReducedPlaceLocalCoordinates ReducedPlaceExistence ReciprocalCoordinateValue

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem hsc (d : ClosureResidueField u) : algebraMap (ClosureResidueField u) (AlgebraicClosure (RatFunc (ClosureResidueField u))) d =
    algebraMap (RatFunc (ClosureResidueField u)) _ (algebraMap (ClosureResidueField u) (RatFunc (ClosureResidueField u)) d) :=
  IsScalarTower.algebraMap_apply (ClosureResidueField u) (RatFunc (ClosureResidueField u)) _ d

theorem y_data (D : Dat l a u) (x : MarkedLineTower l a) (hx : x ∈ D.w) (b : HE.Cl K) (hb : b ∈ u)
    (z : AlgebraicClosure (RatFunc (ClosureResidueField u))) (hJ : D.j (IsLocalRing.residue D.w ⟨x, hx⟩) = z)
    (hzd : z - algebraMap (ClosureResidueField u) (AlgebraicClosure (RatFunc (ClosureResidueField u))) (res u b hb) ≠ 0) :
    ∃ hym : (x - cM l a b)⁻¹ ∈ D.w,
      ps D ⟨(x - cM l a b)⁻¹, hym⟩ = (z - algebraMap (ClosureResidueField u) _ (res u b hb))⁻¹ := by
  have hxb : x - cM l a b ∈ D.w := D.w.sub_mem hx (cM_mem D b hb)
  have hpsx : ps D ⟨x - cM l a b, hxb⟩ = z - algebraMap (ClosureResidueField u) _ (res u b hb) := by
    rw [ps_sub D x _ hx (cM_mem D b hb), ps_c D b hb, hsc]
    exact congrArg (· - _) hJ
  obtain ⟨hymem, hyj⟩ := CompatibleLocalCoordinates.inv_mem D _ hxb (by
    change ps D ⟨x - cM l a b, hxb⟩ ≠ 0
    rw [hpsx]; exact hzd)
  refine ⟨hymem, ?_⟩
  change D.j (IsLocalRing.residue D.w ⟨(x - cM l a b)⁻¹, hymem⟩) = _
  rw [hyj]
  change (ps D ⟨x - cM l a b, hxb⟩)⁻¹ = _
  rw [hpsx]

theorem exists_coe_eq_inv_sub_algebraMap (z : AlgebraicClosure (RatFunc (ClosureResidueField u))) (hz : z ∈ (MarkedLineTower l (abar u a) : IntermediateField _ _))
    (d : ClosureResidueField u) : ∃ yb : MarkedLineTower l (abar u a),
      (yb : AlgebraicClosure (RatFunc (ClosureResidueField u))) = (z - algebraMap (ClosureResidueField u) _ d)⁻¹ :=
  ⟨(⟨z, hz⟩ - cM l (abar u a) d)⁻¹, by
    rw [IntermediateField.coe_inv, AddSubgroupClass.coe_sub, coe_c, ← hsc]⟩

end ReducedPlaceStableValue
end G
end PadicSections
