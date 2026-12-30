import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFixedField.Defs
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTransport.RiemannRochGenus
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.UniqueGoodRingStatements
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B

theorem grdOne2T1GenGlue_fixGen {k₁ L M : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field M]
    [Algebra L M] (N : IntermediateField L M) (U : Subgroup (N ≃ₐ[L] N)) (γ : ℤ) :
    fixedFieldHasGenusEq k₁ U γ ↔ grdOneGen (k₁ := k₁) (grdOne2T1GenM N U) γ := by
  unfold fixedFieldHasGenusEq grdOneGen grdOne2T1GenM
  letI : Algebra k₁ (IntermediateField.fixedField U) :=
    ((algebraMap L (IntermediateField.fixedField U)).comp (algebraMap k₁ L)).toAlgebra
  letI : Algebra k₁ ((IntermediateField.fixedField U).map N.val) :=
    (grdOneIota (k₁ := k₁) ((IntermediateField.fixedField U).map N.val)).toAlgebra
  let e0 := IntermediateField.equivMap (IntermediateField.fixedField U) N.val
  let e : IntermediateField.fixedField U ≃ₐ[k₁] ((IntermediateField.fixedField U).map N.val) :=
    AlgEquiv.ofRingEquiv (f := e0.toRingEquiv) (fun c => e0.commutes (algebraMap k₁ L c))
  exact ⟨fun h => isGenus_of_algEquiv e h, fun h => isGenus_of_algEquiv e.symm h⟩

theorem grdOne2T1GenGlue_fin {L M : Type} [Field L] [Field M] [Algebra L M]
    (N : IntermediateField L M) [FiniteDimensional L N] (U : Subgroup (N ≃ₐ[L] N)) :
    FiniteDimensional L (grdOne2T1GenM N U) :=
  LinearEquiv.finiteDimensional
    (IntermediateField.equivMap (IntermediateField.fixedField U) N.val).toLinearEquiv

theorem grdOne2T1Gen_of (hRes : FixedFieldResidueField) : ResidueCompatibleIsoPreservesGenera := by
  intro hRestrictionMapsStabilizers hTr hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hSt N hN φ hφ U γ
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) :=
    (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W))
      (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  haveI : FiniteDimensional L N := hN.1
  haveI hMf : FiniteDimensional L (grdOne2T1GenM N U) := grdOne2T1GenGlue_fin N U
  have hfwd : ∀ γ' : ℤ, grdOneGen (k₁ := k₁) (grdOne2T1GenM N U) γ' →
      fixedFieldHasGenusEq (IsLocalRing.ResidueField O) (U.map φ.toMonoidHom) γ' := by
    intro γ' hγ
    obtain ⟨h, -, hgen⟩ := hRestrictionMapsStabilizers hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt
      (grdOne2T1GenM N U) hMf γ' hγ
    obtain ⟨e⟩ := hRes hTr hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt N hN φ hφ U h
    letI := (grdOneResHom (grdOneIota (k₁ := k₁) (grdOne2T1GenM N U)) O
      (W.comap (grdOne2T1GenM N U).val.toRingHom) h).toAlgebra
    unfold fixedFieldHasGenusEq
    letI : Algebra (IsLocalRing.ResidueField O) (IntermediateField.fixedField (U.map φ.toMonoidHom)) :=
      ((algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (IntermediateField.fixedField (U.map φ.toMonoidHom))).comp
        (constantResidueToBaseResidue hW)).toAlgebra
    exact isGenus_of_algEquiv e hgen
  rw [grdOne2T1GenGlue_fixGen]
  refine ⟨hfwd γ, fun h2 => ?_⟩
  letI : Algebra k₁ (grdOne2T1GenM N U) := (grdOneIota (k₁ := k₁) (grdOne2T1GenM N U)).toAlgebra
  haveI : IsScalarTower k₁ L (grdOne2T1GenM N U) := IsScalarTower.of_algebraMap_eq' rfl
  have hF : IsFunField k₁ (grdOne2T1GenM N U) := isFunField_of_finiteDimensional₅ (F := L) hC.1
  obtain ⟨⟨g0, hg0⟩, -⟩ := PadicSections.V.CBaseT_base k₁ _ hF
  have h0 : grdOneGen (k₁ := k₁) (grdOne2T1GenM N U) (g0 : ℤ) := hg0
  have h3 := hfwd _ h0
  unfold fixedFieldHasGenusEq at h2 h3
  letI : Algebra (IsLocalRing.ResidueField O) (IntermediateField.fixedField (U.map φ.toMonoidHom)) :=
    ((algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (IntermediateField.fixedField (U.map φ.toMonoidHom))).comp
      (constantResidueToBaseResidue hW)).toAlgebra
  have : γ = (g0 : ℤ) := grdOne2R5_genus_unique h2 h3
  rw [this]
  exact h0

end G
end PadicSections
