import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftSections.FiniteDetection
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftSections.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftSections.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.FiniteDetermination

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem lift_section_continuous : PlaceFixingLiftContinuity := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB hAA hAlg hl hl0 W hWn U hUn hUo
  classical
  have hlA : ((l : ℕ) : A) ≠ 0 := fun h =>
    hl0 ((algebraMap k A).injective (by rw [map_natCast, h, map_zero]))
  have hbase : twBase A F AA l := ⟨hB.2.2.1, baseChange_isFunField k L A F hB, hAA, hAlg, hl, hlA⟩
  obtain ⟨hGal, hCpt, -, -⟩ := galois_towerGroup_isProL A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) hbase
  haveI := hGal
  haveI := hCpt
  have hstab := (towerUnramifiedOutside_holds A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) hbase).2.1 W hWn
  have hW1 : ∀ σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))),
      (∀ a, σ a ∈ W.1 ↔ a ∈ W.1) → σ = 1 := fun σ hσ => by
    have h : σ ∈ twStab W := hσ
    rw [hstab] at h
    exact h
  obtain ⟨E, hEfin, hEU⟩ := (krullTopology_mem_nhds_one_iff F
    (twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))) (U : Set _)).1 (hUo.mem_nhds U.one_mem)
  haveI := hEfin
  obtain ⟨X, hX⟩ := finite_detection_mem_fixingSubgroup_key W.1 hW1 E
  let io : A →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) :=
    (algebraMap F _).comp (algebraMap A F)
  obtain ⟨sA, sT, hsAT⟩ := isFinitelyDetermined_finset L A F io (X.image (algebraMap F _)) (fun x hx => by
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    exact isFinitelyDetermined_F L A F io hB.2.2.2.2.2.2 c)
  let s0 : Finset A := sA ∪ sT
  let E0 : IntermediateField L A := IntermediateField.adjoin L (s0 : Set A)
  haveI : Algebra.IsAlgebraic L A := hB.2.2.2.1
  haveI : FiniteDimensional L E0 :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  refine ⟨E0.fixingSubgroup, E0.fixingSubgroup_isOpen, fun si hsi τ hτA hτL hτW g g' hc => ?_⟩
  have hsi' : ∀ a ∈ s0, si a = a := fun a ha =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hsi a
      (IntermediateField.subset_adjoin L _ (Finset.mem_coe.2 ha))
  have hfix := hsAT τ hτL (fun a ha => by rw [hτA, hsi' a (Finset.mem_union_left _ ha)])
    (fun t ht => by
      show τ (algebraMap F _ (algebraMap A F t)) = algebraMap F _ (algebraMap A F t)
      rw [hτA, hsi' t (Finset.mem_union_right _ ht)])
  exact hEU (hX τ (fun c hc => hfix _ (Finset.mem_image_of_mem _ hc)) hτW g g' hc)

end G
end PadicSections
