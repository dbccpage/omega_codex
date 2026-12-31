import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.BaseChangeSquare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.GeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.MonomialSplitCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderBaseChangeStable
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocalCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLoopBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace LevelSquare

variable {T : MarkedTriple.{u}} {Y : Scheme.{u}} {g : Y ⟶ T.scheme}

theorem smooth_left (S : LevelSquare T g) [AlgebraicGeometry.Smooth g] :
    AlgebraicGeometry.Smooth S.left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) S.isPullback.flip ‹AlgebraicGeometry.Smooth g›

theorem left_comp_structMap (S : LevelSquare T g) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (hq : g ≫ T.structMap = q) :
    S.left ≫ S.structMap = S.top ≫ q := by
  rw [← S.bottom_structMap, ← hq, ← Category.assoc, S.isPullback.w, Category.assoc]

theorem pullbackGen_valid_of_boundaryEquiv (hGeom : MonomialGeomInputs.{u}) (S : LevelSquare T g)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (E : List S.topScheme.IdealSheafData)
    (hE : MarkedTriple.BoundaryEquiv (List.map (fun D => D.comap S.left) S.boundary) E)
    (hV : (S.upTriple k' q E).Valid) :
    (S.triple.pullbackGen S.topScheme k' (S.top ≫ q) S.left).Valid :=
  hGeom.withBoundary_valid (S.upTriple k' q E) hV
    ((S.triple.pullbackGen S.topScheme k' (S.top ≫ q) S.left).boundary) hE.symm

theorem orderAt_comap_left_le (S : LevelSquare T g) (hT : T.Valid)
    (hg : OrderBaseChangeStable T g)
    (hord : ∀ x : ↥S.baseScheme, orderAt S.ideal x ≤ (S.mult : ℕ∞)) (y : ↥S.topScheme) :
    orderAt (S.ideal.comap S.left) y ≤ (S.mult : ℕ∞) :=
  S.orderAt_comap_left_bound hT hg S.ideal _ hord y

end LevelSquare

theorem baseChangeHyp_of_smooth (hG : GeomInputs.{u}) (τ : IsoInvariance.{u}) (n : ℕ)
    (F Faux : Principalization.{u}) (hF : IsOrderRedSpec (fun d => d ≤ n) F Faux)
    (T : MarkedTriple.{u}) (hT : T.Valid) (hdim : T.dim ≤ n) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g]
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (hq : g ≫ T.structMap = q) :
    BaseChangeHyp τ F n T g T.base q := by
  have hgord : OrderBaseChangeStable T g := orderBaseChangeStable_of_smooth T hT g
  refine ⟨?_, ?_, ?_, ?_, hgord⟩
  · intro S hord E hE hV hdimS
    have : AlgebraicGeometry.Smooth S.left := LevelSquare.smooth_left S
    exact hF.smooth_pullback S.triple S.valid (le_trans S.dim_le hdim) hord S.topScheme
      (S.top ≫ q) S.left (LevelSquare.left_comp_structMap S q hq) E hE hV hdimS
      (fun y => LevelSquare.orderAt_comap_left_le S hT hgord hord y)
  · exact inferInstance
  · intro S hmon E hE hmon'
    have : AlgebraicGeometry.Smooth S.left := LevelSquare.smooth_left S
    exact monomialPrincipalization_isPullbackSeq_of_smooth hG.monomialInputs τ S.triple hmon
      S.topScheme (S.top ≫ q) S.left (LevelSquare.left_comp_structMap S q hq) E hE hmon'
  · intro S E hE hV
    have : AlgebraicGeometry.Smooth S.left := LevelSquare.smooth_left S
    exact hG.nonMonomialPart_comap_of_boundaryEquiv_smooth S.triple S.valid S.topScheme
      (S.top ≫ q) S.left (LevelSquare.left_comp_structMap S q hq)
      (LevelSquare.pullbackGen_valid_of_boundaryEquiv hG.monomialInputs S T.base q E hE hV)
      E hE hV

end Hironaka

end
