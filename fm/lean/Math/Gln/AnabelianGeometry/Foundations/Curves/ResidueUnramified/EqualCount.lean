import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueUnramified.FixedPlaceCount

noncomputable section

namespace PadicSections
namespace G

open B

theorem ncard_fixed_valuationSubring_eq_ncard_galoisFixedPlaces {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E]
    [Algebra F E] [Algebra K E] (hKE : ∀ c : K, algebraMap K E c = algebraMap F E (algebraMap K F c))
    (γ : E ≃ₐ[F] E) :
    {v : ValuationSubring E | v ≠ ⊤ ∧ (∀ c : K, algebraMap F E (algebraMap K F c) ∈ v) ∧
        ∀ a, γ a ∈ v ↔ a ∈ v}.ncard = (galoisFixedPlaces (K := K) γ).ncard ∧
      ((galoisFixedPlaces (K := K) γ).Finite →
        {v : ValuationSubring E | v ≠ ⊤ ∧ (∀ c : K, algebraMap F E (algebraMap K F c) ∈ v) ∧
          ∀ a, γ a ∈ v ↔ a ∈ v}.Finite) := by
  rw [setOf_fixed_valuationSubring_eq_image_galoisFixedPlaces hKE γ]
  exact ⟨Set.ncard_image_of_injective _ Subtype.val_injective, fun h => h.image _⟩

set_option maxHeartbeats 1000000 in
theorem layer_fixedPlaceCountEq_of_genera (hFix : FixedPlacesCountEqOfGroupIso) (hRestrictionMapsStabilizers : StableRingGoodOnFiniteLayers)
    (hFun : ResidueCurveFunctionFieldGenus) (hLay : LayerResidueGaloisPrimePowerDegree) : ReductionFixedPlacesCountEq := by
  intro hTr hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hSt
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  intro y hy N hN φ hφ σ hσ
  obtain ⟨hFD, hGal⟩ := hN
  obtain ⟨hFunF, -⟩ := hFun hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt
  obtain ⟨hFD', hGal', m, hm⟩ := hLay hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt N ⟨hFD, hGal⟩
  haveI := hFD
  haveI := hGal
  haveI := hFD'
  haveI := hGal'
  have hdeg : Module.finrank L N = l ^ m := by
    have h1 : Nat.card (N ≃ₐ[L] N) = Module.finrank L N := IsGalois.card_aut_eq_finrank L N
    have h2 : Nat.card (layerResidueField W N ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)] layerResidueField W N) =
        Module.finrank (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N) :=
      IsGalois.card_aut_eq_finrank _ _
    rw [← h1, ← hm, ← h2]
    exact Nat.card_congr φ.toEquiv
  have hGenI := GrdOne2T1Gen_holds hRestrictionMapsStabilizers hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt N
    ⟨hFD, hGal⟩ φ hφ
  have hu := natCast_ne_zero_and_residueField_natCast_ne_zero (k₁ := k₁) (p := p) (l := l) hp hl hpl O
  have hl0 : (l : k₁) ≠ 0 := hu.1
  have hl0' : (l : IsLocalRing.ResidueField O) ≠ 0 := hu.2
  haveI : IsAlgClosed (IsLocalRing.ResidueField O) := PadicSections.K.isAlgClosed_residueField_valuationSubring₈ O
  letI iK : Algebra k₁ N := ((algebraMap L N).comp (algebraMap k₁ L)).toAlgebra
  haveI : IsScalarTower k₁ L N := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI iK' : Algebra (IsLocalRing.ResidueField O) (layerResidueField W N) :=
    ((algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N)).comp
      (algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)))).toAlgebra
  haveI : IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨hfinN, hcard⟩ := hFix l m m hl k₁ L N (IsLocalRing.ResidueField O)
    (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N) hl0 hl0' hC.1 hFunF hdeg hm φ
    (fun U _ γ => hGenI U γ) σ hσ
  have hGenS : ∀ U : Subgroup (layerResidueField W N ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)] layerResidueField W N),
      IsCyclic U → ∀ γ : ℤ, (fixedFieldHasGenusEq (IsLocalRing.ResidueField O) U γ ↔
        fixedFieldHasGenusEq k₁ (U.map φ.symm.toMonoidHom) γ) := by
    intro U _ γ
    have h := hGenI (U.map φ.symm.toMonoidHom) γ
    rw [Subgroup.map_map] at h
    have e : φ.toMonoidHom.comp φ.symm.toMonoidHom = MonoidHom.id _ := by
      ext x; simp
    rw [e, Subgroup.map_id] at h
    exact h.symm
  have hσ' : φ σ ≠ 1 := fun h => hσ (by simpa using congrArg φ.symm h)
  obtain ⟨hfinE, -⟩ := hFix l m m hl (IsLocalRing.ResidueField O)
    (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N) k₁ L N hl0' hl0 hFunF hC.1 hm hdeg φ.symm
    hGenS (φ σ) hσ'
  obtain ⟨cN, fN⟩ := ncard_fixed_valuationSubring_eq_ncard_galoisFixedPlaces (K := k₁) (F := L) (E := N) (fun _ => rfl) σ
  obtain ⟨cE, fE⟩ := ncard_fixed_valuationSubring_eq_ncard_galoisFixedPlaces (K := IsLocalRing.ResidueField O)
    (F := IsLocalRing.ResidueField (towerRingComapBase W)) (E := layerResidueField W N) (fun _ => rfl) (φ σ)
  exact ⟨fN hfinN, fE hfinE, cN.trans (hcard.trans cE.symm)⟩

end G
end PadicSections
