import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.LocalCoordinates

noncomputable section

namespace PadicSections
namespace G
namespace ReducedPlaceExistence

open B GenusZeroSpecialisation HR SpecialisationDatum TowerPlacesOverLinePoints IntegralPolynomialReduction PolynomialValueCongruence CompositeRingCongruentToConstant NumeratorInMaximalIdeal
  IntegralValuedSubring MoebiusPointInjective ReducedPlaceImageRing ReducedPlaceIdealProper ReducedPlaceLocalCoordinates

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem exists_reducedPlace (D : Dat l a u) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (hW : Over l a (a i) W) :
    ∃ Wb : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u a)),
      Over l (abar u a) (abar u a i) Wb ∧
      ∀ (x : MarkedLineTower l a) (hx : x ∈ ResidueDiscSubring D i), congruentToMaximalConstant W.1 (cH l a) u x → ∀ yb : MarkedLineTower l (abar u a),
        (yb : AlgebraicClosure (RatFunc (ClosureResidueField u))) = ps D ⟨x, hx.1⟩ → Wb.1.valuation yb < 1 := by
  obtain ⟨Vb, hRV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring (ReducedImageIdeal D i W hW) (reducedPlaceIdeal_Ir_ne_top D i W hW)
  have key : ∀ (x : MarkedLineTower l a) (hx : x ∈ ResidueDiscSubring D i), congruentToMaximalConstant W.1 (cH l a) u x → ∀ yb : MarkedLineTower l (abar u a),
      (yb : AlgebraicClosure (RatFunc (ClosureResidueField u))) = ps D ⟨x, hx.1⟩ → Vb.valuation yb < 1 := by
    intro x hx hm yb e
    have hR : yb ∈ ReducedImageSubring D i := (mem_reducedImageSubring D i yb).2 ⟨x, hx, e⟩
    have hI : (⟨yb, hR⟩ : ReducedImageSubring D i) ∈ ReducedImageIdeal D i W hW := (mem_residueDiscIdeal_iff D i W hW _).2 ⟨x, hx, hm, e⟩
    exact (ValuationSubring.mem_nonunits_iff Vb).1 (hIV ⟨_, hI, rfl⟩)
  have hc : ∀ c : ClosureResidueField u, cM l (abar u a) c ∈ Vb := by
    intro c
    obtain ⟨x, hx, e⟩ := cst D i c
    exact hRV ((mem_reducedImageSubring D i _).2 ⟨x, hx, e⟩)
  have mk : ∀ (r : MarkedLineTower l (abar u a)) (q : RatFunc (ClosureResidueField u)),
      algebraMap (RatFunc (ClosureResidueField u)) (MarkedLineTower l (abar u a)) q = r → q ≠ 0 → Vb.valuation r < 1 →
      ∃ Wb : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u a)),
        Wb.1 = Vb ∧ ∃ V : HPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)),
          V.1 = Vb.comap (algebraMap (RatFunc (ClosureResidueField u)) (MarkedLineTower l (abar u a))) ∧ V.1.valuation q < 1 := by
    intro r q hq hq0 hv
    have hr0 : r ≠ 0 := by
      rw [← hq]; exact (_root_.map_ne_zero _).2 hq0
    refine ⟨⟨Vb, ne_top_of Vb r hr0 hv, hc⟩, rfl,
      ⟨Vb.comap (algebraMap (RatFunc (ClosureResidueField u)) (MarkedLineTower l (abar u a))), fun c => hc c, ?_⟩, rfl, ?_⟩
    · exact ne_top_of _ q hq0 (by rw [comap_val_lt, hq]; exact hv)
    · rw [comap_val_lt, hq]; exact hv
  have hspec : ∃ (r : MarkedLineTower l (abar u a)) (q : RatFunc (ClosureResidueField u)),
      algebraMap (RatFunc (ClosureResidueField u)) (MarkedLineTower l (abar u a)) q = r ∧ q ≠ 0 ∧ Vb.valuation r < 1 ∧
      ∀ V : HPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)), V.1.valuation q < 1 → OverPt (abar u a i) V := by
    rcases Option.eq_none_or_eq_some (abar u a i) with hab | ⟨ab, hab⟩
    · obtain ⟨x0, hx0, hm0, e0⟩ := exists_mem_Bs_ps_eq_inv_tM D i W hW hab
      refine ⟨_, (RatFunc.X)⁻¹, by rw [map_inv₀]; rfl, inv_ne_zero RatFunc.X_ne_zero,
        key x0 hx0 hm0 _ e0, fun V hVv => ?_⟩
      rw [hab]
      show 1 < V.1.valuation RatFunc.X
      have h0 : 0 < V.1.valuation RatFunc.X :=
        lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).2 RatFunc.X_ne_zero))
      rw [map_inv₀] at hVv
      exact (inv_lt_one₀ h0).1 hVv
    · obtain ⟨x0, hx0, hm0, e0⟩ := exists_ps_eq_tM_sub_cM D i W hW ab hab
      refine ⟨_, RatFunc.X - algebraMap (ClosureResidueField u) _ ab, by rw [map_sub]; rfl, ?_,
        key x0 hx0 hm0 _ e0, fun V hVv => ?_⟩
      · intro h0
        apply tM_sub_cM_ne_zero (l := l) (a := abar u a) ab
        rw [show tM l (abar u a) - cM l (abar u a) ab =
          algebraMap (RatFunc (ClosureResidueField u)) (MarkedLineTower l (abar u a)) (RatFunc.X - algebraMap (ClosureResidueField u) _ ab) by
            rw [map_sub]; rfl, h0, map_zero]
      · rw [hab]; exact hVv
  obtain ⟨r, q, hq, hq0, hv, hO'⟩ := hspec
  obtain ⟨Wb, hWb, V, hV, hVv⟩ := mk r q hq hq0 hv
  have hOv : Over l (abar u a) (abar u a i) Wb := by
    refine ⟨V, hO' V hVv, ?_⟩
    rw [hV, hWb]
  refine ⟨Wb, hOv, fun x hx hm yb e => ?_⟩
  rw [hWb]; exact key x hx hm yb e

end ReducedPlaceExistence
end G
end PadicSections
