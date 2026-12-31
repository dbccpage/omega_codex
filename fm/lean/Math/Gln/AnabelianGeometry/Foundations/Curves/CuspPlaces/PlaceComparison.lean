import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CuspPlaces.LayerStatements
import Gln.AnabelianGeometry.Foundations.Curves.CuspPlaces.PlaceFiniteness
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.Algebraic

noncomputable section

namespace PadicSections
namespace G

open B

theorem layer_residue_fixed_places_comparison : LayerResidueFixedPlacesComparison := by
  intro hT hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hSt
  let _ : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  let _ : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
    (baseResidueToAlgebraicClosure W).toAlgebra
  intro N hN _ φ hφ Wp σ₀ hσ₀ hgen
  let _ : Algebra (IsLocalRing.ResidueField O) (layerResidueField W N) :=
    ((algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N)).comp (constantResidueToBaseResidue hW)).toAlgebra
  have halg := residueClosure_isAlgebraic hT hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt
  have hres : ∀ χ : towerGaloisGroup₂ k₁ L A l (Set.range S), ∀ a : W, ∀ haN : (a : twT k₁ L A l (Set.range S)) ∈ N,
      ((φ (χ.restrictNormal N) ⟨grdOneRed W a, IntermediateField.subset_adjoin _ _ ⟨a, haN, rfl⟩⟩ :
        layerResidueField W N) : AlgebraicClosure (IsLocalRing.ResidueField W)) =
        grdOneRed W ⟨χ a, (hSt χ a).2 a.2⟩ := by
    intro χ a haN
    have e : (((χ.restrictNormal N) ⟨a, haN⟩ : N) : twT k₁ L A l (Set.range S)) = χ a :=
      AlgEquiv.restrictNormal_commutes χ N ⟨a, haN⟩
    have hW' : (((χ.restrictNormal N) ⟨a, haN⟩ : N) : twT k₁ L A l (Set.range S)) ∈ W := by
      rw [e]; exact (hSt χ a).2 a.2
    rw [hφ (χ.restrictNormal N) a haN hW']
    exact congrArg (grdOneRed W) (Subtype.ext e)
  have hact : ∀ τ ∈ twStab Wp, ∀ a : W, ∀ haN : (a : twT k₁ L A l (Set.range S)) ∈ N, ∃ m : ℤ,
      (((φ (σ₀.restrictNormal N) ^ m) ⟨grdOneRed W a, IntermediateField.subset_adjoin _ _ ⟨a, haN, rfl⟩⟩ :
        layerResidueField W N) : AlgebraicClosure (IsLocalRing.ResidueField W)) =
        grdOneRed W ⟨τ a, (hSt τ a).2 a.2⟩ := by
    intro τ hτ a haN
    obtain ⟨m, hm⟩ := hgen τ hτ
    refine ⟨m, ?_⟩
    have hpow : φ (σ₀.restrictNormal N) ^ m = φ ((σ₀ ^ m).restrictNormal N) := by
      rw [← map_zpow]
      exact congrArg φ (map_zpow (AlgEquiv.restrictNormalHom N) σ₀ m).symm
    rw [hpow, hres _ a haN]
    exact congrArg (grdOneRed W) (Subtype.ext (hm a haN).symm)
  have hA : ∀ z, algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) z
      = algebraMap (IsLocalRing.ResidueField W) _ (grdOneLM W z) := fun _ => rfl
  have hK : ∀ c, ((algebraMap (IsLocalRing.ResidueField O) (layerResidueField W N) c : layerResidueField W N) :
      AlgebraicClosure (IsLocalRing.ResidueField W)) =
        algebraMap (IsLocalRing.ResidueField W) _ (grdOneLM W (constantResidueToBaseResidue hW c)) := fun _ => rfl
  refine ⟨fun hF => placeCorrespondence_finite N hW hSt hA hK (twStab Wp) (φ (σ₀.restrictNormal N)) σ₀ hσ₀
    (fun a haN => hres σ₀ a haN) hF, fun ⟨Q, hQ⟩ => ⟨_, placeCorrespondence_mem N hW hSt hA hK halg
      (twStab Wp) (φ (σ₀.restrictNormal N)) hact Q hQ⟩⟩

end G
end PadicSections
