import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.ClassDefs
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTransport.RiemannRochGenus
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.FiniteLayerStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B

def LayerResidueFieldIso : Prop :=
  CyclicQuotientCountsTransfer → UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), ∀ hW : TowerValuationLiesOver O W, IsGaloisStableTowerValuation W →
    letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
    ∀ Sb : Fin n → HPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)),
      HR.IsHyperbolicCurveData (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) g Sb →
      ∀ hin : (∀ a : W, grdOneRed W a ∈ twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)),
    ∀ ρ : towerGaloisGroup₂ (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb) →* towerGaloisGroup₂ k₁ L A l (Set.range S), Continuous ρ → Function.Surjective ρ →
      (∀ (τ : towerGaloisGroup₂ (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)) (a : W) (h : ρ τ a ∈ W),
        ((τ ⟨_, hin a⟩ : twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)) : AlgebraicClosure (IsLocalRing.ResidueField W)) = grdOneRed W ⟨ρ τ a, h⟩) →
        ∀ X : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)), IsOpen (X : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) →
        ∀ h : valuationLiesOverAlong (grdOneIota (k₁ := k₁) (IntermediateField.fixedField X)) O
            (W.comap (IntermediateField.fixedField X).val.toRingHom),
          letI := (grdOneResHom (grdOneIota (k₁ := k₁) (IntermediateField.fixedField X)) O
            (W.comap (IntermediateField.fixedField X).val.toRingHom) h).toAlgebra
          letI := (grdOneIota (k₁ := IsLocalRing.ResidueField O)
            (IntermediateField.fixedField (X.comap ρ))).toAlgebra
          Nonempty (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField X).val.toRingHom) ≃ₐ[IsLocalRing.ResidueField O]
            IntermediateField.fixedField (X.comap ρ))


theorem layerGeneraEqual_of_residueFieldIso (hStabF : StableRingGoodOnFiniteLayers) (hIso : LayerResidueFieldIso) : LayerGeneraEqual := by
  intro hTr hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfg S hC hG O hO hIn W hW hSt
  intro Sb hCb hin ρ hρc hρs hcomp X hX gX hgX
  have hGal : IsGalois L (twT k₁ L A l (Set.range S)) := isGalois_proLTower k₁ L A l (Set.range S)
  have hXc : IsClosed (X : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) := Subgroup.isClosed_of_isOpen X hX
  have hfix : (IntermediateField.fixedField X).fixingSubgroup = X :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨X, hXc⟩
  have hfd : FiniteDimensional L (IntermediateField.fixedField X) := by
    rw [← InfiniteGalois.isOpen_iff_finite, hfix]
    exact hX
  obtain ⟨h, -, hgen⟩ := hStabF hPic p l n g hp hl hpl k₁ L A hfg S hC hG O hO hIn W hW hSt
    (IntermediateField.fixedField X) hfd gX hgX
  obtain ⟨e⟩ := hIso hTr hPic p l n g hp hl hpl k₁ L A hfg S hC hG O hO hIn W hW hSt Sb hCb hin ρ hρc hρs
    hcomp X hX h
  let _ := (grdOneResHom (grdOneIota (k₁ := k₁) (IntermediateField.fixedField X)) O
    (W.comap (IntermediateField.fixedField X).val.toRingHom) h).toAlgebra
  let _ : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) :=
    (constantResidueToBaseResidue hW).toAlgebra
  let _ : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
    (baseResidueToAlgebraicClosure W).toAlgebra
  let _ := (grdOneIota (k₁ := IsLocalRing.ResidueField O)
    (IntermediateField.fixedField (X.comap ρ))).toAlgebra
  exact isGenus_of_algEquiv e hgen

end G
end PadicSections
