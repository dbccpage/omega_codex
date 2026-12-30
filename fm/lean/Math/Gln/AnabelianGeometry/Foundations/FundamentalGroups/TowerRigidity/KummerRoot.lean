import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerRigidity.KummerReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.PicardTorsion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity

noncomputable section

namespace PadicSections.G

open B

theorem genRigRoot : DivisibleDivisorHasRootInTower := by
  intro k L A _ _ _ _ _ hk hA halg hL l hl hl0 S N hN
  letI := GenRigAlg k L A N
  intro n f D hf hfD
  obtain ⟨hNT, hNfd, _⟩ := hN
  set T := twT k L A l S
  haveI : IsGalois L T := isGalois_proLTower k L A l S
  set N' : IntermediateField L T := IntermediateField.restrict hNT
  haveI : FiniteDimensional L N' :=
    LinearEquiv.finiteDimensional (IntermediateField.restrictAlgEquiv hNT).toLinearEquiv
  set H : Subgroup (towerGaloisGroup₂ k L A l S) := N'.fixingSubgroup
  have hHo : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) := N'.fixingSubgroup_isOpen
  have hfix : IntermediateField.fixedField H = N' := InfiniteGalois.fixedField_fixingSubgroup N'
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ (k := k) l hl hl0
  have hB : twBase k L A l := ⟨hk, hL, hA, halg, hl, hl0⟩
  have hK := (towerKummerTheory_of_layerTowerEqTower twLayer k L A l S hB z hz H hHo n).1
  letI := layerConstantAlgebra H
  let eA : N ≃ₐ[L] towerLayerField H :=
    (IntermediateField.restrictAlgEquiv hNT).trans (IntermediateField.equivOfEq hfix.symm)
  let eF : N ≃+* towerLayerField H := eA.toRingEquiv
  have hcompat : ∀ c : k, eF (algebraMap k N c) = algebraMap k (towerLayerField H) (RingEquiv.refl k c) := by
    intro c
    show eA (algebraMap L N (algebraMap k L c)) = algebraMap L (towerLayerField H) (algebraMap k L c)
    exact eA.commutes _
  have hD' := (PicZeroTorsionTransport.isDivOf_iff (RingEquiv.refl k) eF hcompat f ((l ^ n) • D)).1 hfD
  have hf' : eF f ≠ 0 := by simpa using hf
  have hU : Units.mk0 (eF f) hf' ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ n) := by
    refine ⟨_, hD', fun V _ => ?_⟩
    rw [map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]
    push_cast
    exact dvd_mul_right _ _
  obtain ⟨y, hy⟩ := hK _ hU
  refine ⟨y, ?_⟩
  have := congrArg (fun t : T => (t : A)) hy
  simp only [IntermediateField.coe_pow] at this
  exact this

end PadicSections.G
