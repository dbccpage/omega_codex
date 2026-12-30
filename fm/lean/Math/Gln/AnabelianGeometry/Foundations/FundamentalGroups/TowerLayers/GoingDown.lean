import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.GoingDownGeneral
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.GoingUp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_prime_pow_fixes_of_le_proLTower (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (S : Set (HPlace k L)) (C : IntermediateField L A) (hCT : C ≤ twT k L A l S)
    (hC : FiniteDimensional L C) :
    ∃ b : ℕ, ∀ ρ : A ≃ₐ[L] A, ∀ x ∈ C, (ρ ^ (l ^ b)) x = x := by
  classical
  have := isGalois_proLTower k L A l S
  let bs := Module.finBasis L C
  let t : Finset (twT k L A l S) :=
    Finset.univ.image (fun i => (⟨(bs i : A), hCT (bs i).2⟩ : twT k L A l S))
  obtain ⟨b, hb⟩ := exists_l_pow_fixes_finset_tower k L A l S t
  refine ⟨b, fun ρ x hx => ?_⟩
  let g := AlgEquiv.restrictNormalHom (twT k L A l S) ρ
  have hfix : ∀ i, (ρ ^ (l ^ b)) (bs i : A) = bs i := by
    intro i
    let z : twT k L A l S := ⟨(bs i : A), hCT (bs i).2⟩
    have hz : z ∈ t := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have h1 := AlgEquiv.restrictNormal_commutes (ρ ^ (l ^ b)) (twT k L A l S) z
    have h2 : (ρ ^ (l ^ b)).restrictNormal (twT k L A l S) = g ^ (l ^ b) := by
      rw [← map_pow]; rfl
    rw [h2, hb g z hz] at h1
    exact h1.symm
  have hx' : x = ∑ i, (bs.repr ⟨x, hx⟩ i) • (bs i : A) := by
    have := congrArg (fun z : C => (z : A)) (bs.sum_repr ⟨x, hx⟩)
    simp only at this
    refine this.symm.trans ?_
    rw [IntermediateField.coe_sum]
    rfl
  have : x ∈ algEquivFixedIntermediateField (ρ ^ (l ^ b)) := by
    rw [hx']
    exact sum_mem fun i _ => IntermediateField.smul_mem _ (hfix i)
  exact this

set_option synthInstance.maxHeartbeats 200000 in
theorem proLTower_going_down : ProLTowerGoingDown := by
  intro k L A _ _ _ _ _ l S hb H hH
  letI := layerConstantAlgebra H
  letI := layerAmbientAlgebra H
  intro E hE
  obtain ⟨_, _, hA, hAlg, hl, _⟩ := hb
  haveI : FiniteDimensional L (towerLayerField H) := finiteDimensional_fixedField_of_isOpen H hH
  have := isGalois_proLTower k L A l S
  let F : IntermediateField L A := (IntermediateField.fixedField H).map (twT k L A l S).val
  haveI : FiniteDimensional L F :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap _ _).toLinearEquiv
  have hF : ∀ x : towerLayerField H, algebraMap (towerLayerField H) A x ∈ F := fun x => ⟨(x : twT k L A l S), x.2, rfl⟩
  have hFs : ∀ y ∈ F, ∃ x : towerLayerField H, algebraMap (towerLayerField H) A x = y := by
    rintro y ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  have hFT : F ≤ twT k L A l S := by
    rintro y ⟨z, _, rfl⟩
    exact z.2
  exact mem_proLTower_going_down_general l hl (fun y => rfl) (fun c => rfl) S (layerPlaces₂ H) (fun V hV => hV) F hF hFs
    (twT k L A l S) hFT (fun C hCT hC => exists_prime_pow_fixes_of_le_proLTower k L A l S C hCT hC)
    (fun C hCT hC => ((towerUnramifiedOutside_holds k L A l S ⟨‹_›, ‹_›, hA, hAlg, hl, ‹_›⟩).1 C hCT hC).1) E hE

end G
end PadicSections

end
