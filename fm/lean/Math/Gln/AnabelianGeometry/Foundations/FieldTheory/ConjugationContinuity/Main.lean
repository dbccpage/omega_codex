import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.FiniteDetermination
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.GaloisCorrectionKey

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem liftContinuity_of_extension (hExt : TowerAutomorphismExtension) : LiftActionContinuous := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB hAA hAlg hl hl0 S hS io hio U _ hUo
  classical
  haveI : IsGalois F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) := twT_isGalois A F AA l _
  haveI : IsGalois L (twT k L A l S) := twT_isGalois k L A l S
  haveI : Algebra.IsAlgebraic L A := hB.2.2.2.1
  obtain ⟨E, hEfin, hEU⟩ := (krullTopology_mem_nhds_one_iff F (twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (U : Set _)).1 (hUo.mem_nhds U.one_mem)
  let K : IntermediateField F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) :=
    IntermediateField.adjoin F (Set.range io)
  obtain ⟨X, hXK, hX⟩ := liftContinuity_keyGal E K
  obtain ⟨sA, sT, hsAT⟩ := isFinitelyDetermined_finset L A F io X
    (fun x hx => isFinitelyDetermined_adjoin L A F io hB.2.2.2.2.2.2 x (hXK x hx))
  let s0 : Set A := (sA : Set A) ∪ (fun t : twT k L A l S => (t : A)) '' (sT : Set _)
  haveI : Finite s0 := (sA.finite_toSet.union (sT.finite_toSet.image _)).to_subtype
  let E0 : IntermediateField L A := IntermediateField.adjoin L s0
  haveI : FiniteDimensional L E0 :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  refine ⟨E0.fixingSubgroup, E0.fixingSubgroup_isOpen, fun si hsi => ?_⟩
  have hsi' : ∀ a ∈ s0, si a = a := fun a ha =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hsi a (IntermediateField.subset_adjoin L s0 ha)
  let hr : twT k L A l S ≃ₐ[L] twT k L A l S := si.restrictNormal (twT k L A l S)
  have hrc : ∀ y : twT k L A l S, ((hr y : twT k L A l S) : A) = si (y : A) := fun y =>
    AlgEquiv.restrictNormal_commutes si (twT k L A l S) y
  obtain ⟨τ0, hτ0io, hτ0A⟩ := (hExt k L A F AA l hB hAA hAlg hl hl0 S hS io hio si.toRingEquiv
    hr.toRingEquiv
    (fun a => ⟨a, si.commutes a, hr.commutes a⟩)
    (fun a => ⟨a, si.symm.commutes a, hr.symm.commutes a⟩)
    (fun c => ⟨c, by
      change si (algebraMap k A c) = _
      rw [IsScalarTower.algebraMap_apply k L A, si.commutes]⟩)
    (fun c => ⟨c, by
      change si.symm (algebraMap k A c) = _
      rw [IsScalarTower.algebraMap_apply k L A, si.symm.commutes]⟩)
    (fun V hV V' hV' => by
      have : V' = V := Subtype.ext (by ext a; exact (hV' a a (si.commutes a)).symm)
      rw [this]; exact hV)).1
  have hrt : ∀ t : twT k L A l S, (t : A) ∈ s0 → hr t = t := fun t ht =>
    Subtype.ext (by rw [hrc]; exact hsi' _ ht)
  have hfix : ∀ x ∈ X, τ0 x = x := hsAT τ0
    (fun a => by
      rw [← hio a, show τ0 (io (algebraMap L _ a)) = io (hr.toRingEquiv (algebraMap L _ a)) from
        hτ0io _]
      exact congrArg io (hr.commutes a))
    (fun a ha => by
      rw [hτ0A]; exact congrArg (fun x => algebraMap F _ (algebraMap A F x)) (hsi' a (Or.inl ha)))
    (fun t ht => by rw [hτ0io]; exact congrArg io (hrt t (Or.inr ⟨t, ht, rfl⟩)))
  obtain ⟨τ, hτK, hτc⟩ := hX τ0 hfix
  refine ⟨τ, ⟨fun y y' hy => ?_, fun b => ?_⟩, fun g g' hc => hEU (hτc g g' hc)⟩
  · have hy' : hr y = y' := Subtype.ext (by rw [hrc, hy])
    have h1 : io y ∈ K := IntermediateField.subset_adjoin F _ ⟨y, rfl⟩
    have h2 : τ0 (io y) ∈ K := by
      rw [hτ0io]; exact IntermediateField.subset_adjoin F _ ⟨_, rfl⟩
    rw [hτK _ h1 h2, hτ0io]
    exact congrArg io hy'
  · have h1 : algebraMap F _ (algebraMap A F b) ∈ K := K.algebraMap_mem _
    have h2 : τ0 (algebraMap F _ (algebraMap A F b)) ∈ K := by
      rw [hτ0A]; exact K.algebraMap_mem _
    rw [hτK _ h1 h2, hτ0A]
    rfl

end G
end PadicSections
