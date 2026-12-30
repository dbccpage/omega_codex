import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.InvariantValue

noncomputable section

namespace PadicSections
namespace G

open TowerPlacesOverLinePoints IntegralPolynomialReduction CompositeRingCongruentToConstant NumeratorInMaximalIdeal IntegralValuedSubring MoebiusPointInjective
  ReducedPlaceImageRing ReducedPlaceLocalCoordinates ReducedPlaceExistence ReciprocalCoordinateValue ReducedPlaceStableValue

open GenusZeroSpecialisation in
theorem existsPlaceWithInertiaStableValue_avoid {K : Type} [Field K] (u : ValuationSubring (HE.Cl K)) (T : Set (ClosureResidueField u))
    (hT : T.Finite) : ∃ b : HE.Cl K, ∃ hb : b ∈ u, res u b hb ∉ T := by
  have hk : IsAlgClosed (ClosureResidueField u) := GrdNineADropBasic_res_algClosed u
  have hinf : Infinite (ClosureResidueField u) := @IsAlgClosed.instInfinite (ClosureResidueField u) _ hk
  obtain ⟨d, hd⟩ := hT.exists_notMem
  obtain ⟨⟨b, hb⟩, hres⟩ := IsLocalRing.residue_surjective d
  exact ⟨b, hb, by rw [show res u b hb = d from hres]; exact hd⟩

open B GenusZeroSpecialisation HR SpecialisationDatum MoebiusChainField in
theorem existsPlaceWithInertiaStableValue_core2 {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)}
    {u : ValuationSubring (HE.Cl K)} (D : Dat l a u) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (hW : Over l a (a i) W)
    (Wb : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u a)))
    (hWbk : ∀ (x : MarkedLineTower l a) (hx : x ∈ ResidueDiscSubring D i), congruentToMaximalConstant W.1 (cH l a) u x → ∀ yb : MarkedLineTower l (abar u a),
        (yb : AlgebraicClosure (RatFunc (ClosureResidueField u))) = ps D ⟨x, hx.1⟩ → Wb.1.valuation yb < 1)
    (σ : MarkedLineGaloisGroup l a) (hσ : σ ∈ twStab W) (z : AlgebraicClosure (RatFunc (ClosureResidueField u)))
    (hzM : z ∈ (MarkedLineTower l (abar u a) : IntermediateField _ _))
    (bb : ClosureResidueField u) (y : MarkedLineTower l a) (hymem : y ∈ D.w) (hyB : y ∈ ResidueDiscSubring D i)
    (hpsy : ps D ⟨y, hymem⟩ = (z - algebraMap (ClosureResidueField u) _ bb)⁻¹)
    (hzd : z - algebraMap (ClosureResidueField u) (AlgebraicClosure (RatFunc (ClosureResidueField u))) bb ≠ 0) :
    ∃ (bb cb : ClosureResidueField u) (yb : MarkedLineTower l (abar u a)),
      z - algebraMap (ClosureResidueField u) _ bb ≠ 0 ∧
      (yb : AlgebraicClosure (RatFunc (ClosureResidueField u))) = 1 / (z - algebraMap (ClosureResidueField u) _ bb) ∧
      Wb.1.valuation (yb - cM l (abar u a) cb) < 1 ∧
      Wb.1.valuation (D.sp σ yb - cM l (abar u a) cb) < 1 := by
  obtain ⟨c0, hc0, hv0⟩ := hyB.2 W (a i) hW rfl
  have hc0m : c0 ∈ u := (u.valuation_le_one_iff _).1 hc0
  have hyb : ∃ yb : MarkedLineTower l (abar u a), (yb : AlgebraicClosure (RatFunc (ClosureResidueField u))) = (z - algebraMap (ClosureResidueField u) _ bb)⁻¹ :=
    @exists_coe_eq_inv_sub_algebraMap K _ l n a u z hzM bb
  obtain ⟨yb, hcoe⟩ := hyb
  have hcoe' : (yb : AlgebraicClosure (RatFunc (ClosureResidueField u))) = ps D ⟨y, hymem⟩ := by
    rw [hcoe, hpsy]
  refine ⟨bb, res u c0 hc0m, yb, hzd, by rw [hcoe, one_div], ?_, ?_⟩
  · exact val_at D i W Wb hWbk _ hyB c0 hc0m hv0 yb hcoe'
  · have hcomp := D.comp σ _ hymem yb hcoe'
    have hσB : σ y ∈ ResidueDiscSubring D i := deck_apply_mem_Bs D i σ hyB
    have hv1 : W.1.valuation (σ y - cH l a c0) < 1 := by
      have := stab_lt W σ hσ _ hv0
      rwa [map_sub, sig_c] at this
    exact val_at D i W Wb hWbk _ hσB c0 hc0m hv1 _ hcomp

open B GenusZeroSpecialisation HR SpecialisationDatum MoebiusChainField in
theorem existsPlaceWithInertiaStableValue_core {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)}
    {u : ValuationSubring (HE.Cl K)} (D : Dat l a u) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (hW : Over l a (a i) W)
    (Wb : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u a)))
    (hWbk : ∀ (x : MarkedLineTower l a) (hx : x ∈ ResidueDiscSubring D i), congruentToMaximalConstant W.1 (cH l a) u x → ∀ yb : MarkedLineTower l (abar u a),
        (yb : AlgebraicClosure (RatFunc (ClosureResidueField u))) = ps D ⟨x, hx.1⟩ → Wb.1.valuation yb < 1)
    (σ : MarkedLineGaloisGroup l a) (hσ : σ ∈ twStab W) (z : AlgebraicClosure (RatFunc (ClosureResidueField u)))
    (hzM : z ∈ (MarkedLineTower l (abar u a) : IntermediateField _ _))
    (Sz : Set (Option (ClosureResidueField u))) (x : MarkedLineTower l a) (hx : x ∈ D.w) (hSf : Sz.Finite)
    (hJ : D.j (IsLocalRing.residue D.w ⟨x, hx⟩) = z)
    (hnc : ∀ d : ClosureResidueField u, z ≠ algebraMap (ClosureResidueField u) _ d)
    (hred : ∀ (i : Fin n) (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
        (be : Option (HE.Cl K)), Over l a be W → redPt u be = abar u a i →
        (∃ c : HE.Cl K, W.1.valuation (x - cM l a c) < 1 ∧ redPt u (some c) ∈ Sz) ∨
          1 < W.1.valuation x) :
    ∃ (bb cb : ClosureResidueField u) (yb : MarkedLineTower l (abar u a)),
      z - algebraMap (ClosureResidueField u) _ bb ≠ 0 ∧
      (yb : AlgebraicClosure (RatFunc (ClosureResidueField u))) = 1 / (z - algebraMap (ClosureResidueField u) _ bb) ∧
      Wb.1.valuation (yb - cM l (abar u a) cb) < 1 ∧
      Wb.1.valuation (D.sp σ yb - cM l (abar u a) cb) < 1 := by
  have hT : {d : ClosureResidueField u | some d ∈ Sz}.Finite := hSf.preimage (Option.some_injective _).injOn
  obtain ⟨b, hb, hd⟩ := existsPlaceWithInertiaStableValue_avoid u _ hT
  have hzd : z - algebraMap (ClosureResidueField u) (AlgebraicClosure (RatFunc (ClosureResidueField u))) (res u b hb) ≠ 0 :=
    sub_ne_zero.2 (hnc _)
  have hyd : ∃ hym : (x - cM l a b)⁻¹ ∈ D.w,
      ps D ⟨(x - cM l a b)⁻¹, hym⟩ = (z - algebraMap (ClosureResidueField u) _ (res u b hb))⁻¹ :=
    @y_data K _ l n a u D x hx b hb z hJ hzd
  obtain ⟨hymem, hpsy⟩ := hyd
  have hdav : ∀ (c : HE.Cl K) (hc : c ∈ u), some (res u c hc) ∈ Sz → res u c hc ≠ res u b hb := by
    intro c hc hS e
    apply hd
    show some (res u b hb) ∈ Sz
    rw [← e]; exact hS
  exact existsPlaceWithInertiaStableValue_core2 D i W hW Wb hWbk σ hσ z hzM _ _ hymem
    ⟨hymem, fun W' be hbe hredb => wu_inv_sub_const W' x Sz b hb hdav (hred i W' be hbe hredb)⟩ hpsy hzd

open B GenusZeroSpecialisation HR SpecialisationDatum MoebiusChainField in
theorem existsPlaceWithInertiaStableValue_of (hC : NormalisedChainInTower) (hLu : ChainLiftWithReducedValues) : ExistsPlaceWithInertiaStableValue := by
  intro K _ p l n a u hl hn ha hu D i W hW
  obtain ⟨Wb, hWbO, hWbk⟩ := exists_reducedPlace D i W hW
  refine ⟨Wb, hWbO, fun σ hσ z Sz hz => ?_⟩
  obtain ⟨hzM, -⟩ := hC (ClosureResidueField u) l n (abar u a) (GrdNineADropBasic_res_algClosed u) hl
    (CompatibleLocalCoordinates.l_ne hl hu).1 hn (ReducedPointsNormalised.ptNorm_reduced_tuple ha hu) z Sz hz
  obtain ⟨x, hx, hSf, hJ, hnc, hred⟩ := hLu K p l n a u hl hn ha hu D z Sz hz
  exact existsPlaceWithInertiaStableValue_core D i W hW Wb hWbk σ hσ z hzM Sz x hx hSf hJ hnc hred

theorem existsPlaceWithInertiaStableValue_holds : ExistsPlaceWithInertiaStableValue := existsPlaceWithInertiaStableValue_of normalisedChainInTower_holds chainLiftWithReducedValues_holds

end G
end PadicSections
