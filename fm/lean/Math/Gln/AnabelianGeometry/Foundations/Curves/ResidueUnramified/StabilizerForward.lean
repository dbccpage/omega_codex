import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueUnramified.LayerResidueImage
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.StabiliserImage
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B

theorem cuspStabilizer_forward : CuspStabilizerReductionForward := by
  intro hTr hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hSt
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  intro y hy N hN φ hφ i Wp hWp hkeep σ hσ
  haveI : IsGalois L (twT k₁ L A l (Set.range S)) := isGalois_proLTower k₁ L A l (Set.range S)
  haveI : Normal L N := hN.2.to_normal
  obtain ⟨s, hs, hsσ⟩ := StabilizerLifting.lift (L := L) (K₀ := N) (K₁ := twT k₁ L A l (Set.range S))
    (AlgEquiv.restrictNormalHom N) (fun s y => AlgEquiv.restrictNormal_commutes s N y) Wp.1 _ rfl σ hσ
  have key : ∀ x : N, ((σ x : N) : twT k₁ L A l (Set.range S)) = s (x : twT k₁ L A l (Set.range S)) := by
    intro x
    rw [← hsσ]
    exact AlgEquiv.restrictNormal_commutes s N x
  have hsk : stabilizesResiduePlace hSt s (y i) := hkeep s hs
  intro b
  obtain ⟨a, haN, hab⟩ := exists_reduction_eq_of_mem_layerResidueField W N (fun _ => rfl) b b.2
  have hb : b = ⟨grdOneRed W a, IntermediateField.subset_adjoin _ _ ⟨a, haN, rfl⟩⟩ := Subtype.ext hab.symm
  subst hb
  have hW' : ((σ ⟨a, haN⟩ : N) : twT k₁ L A l (Set.range S)) ∈ W := by
    rw [key]; exact (hSt s a).2 a.2
  have hc := hφ σ a haN hW'
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  change ((φ σ ⟨grdOneRed W a, _⟩ : layerResidueField W N) : AlgebraicClosure (IsLocalRing.ResidueField W)) ∈ y i ↔
    grdOneRed W a ∈ y i
  rw [hc]
  rw [show (⟨_, hW'⟩ : W) = ⟨s a, (hSt s a).2 a.2⟩ from Subtype.ext (key ⟨a, haN⟩)]
  exact (hsk a).symm

end G
end PadicSections
