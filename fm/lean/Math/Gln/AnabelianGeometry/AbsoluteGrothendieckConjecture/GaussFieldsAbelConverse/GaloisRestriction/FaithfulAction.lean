import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.IsometricAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.PadicGaloisTowers.Gal

variable {p : ℕ} [Fact p.Prime]

theorem padicInertia_eq_of_smul_eq (h h' : padicInertiaSubgroup p) (e : ∀ z : ℂ_[p], h • z = h' • z) : h = h' := by
  apply Subtype.ext
  apply AlgEquiv.ext
  intro a
  have h1 := e (a : ℂ_[p])
  rw [re_smul_coe, re_smul_coe, padicAbsGalois_smul_coe, padicAbsGalois_smul_coe] at h1
  exact padicAlgCl_coe_injective h1

theorem re_galois (U : Subgroup (padicInertiaSubgroup p)) (hU : IsOpen (U : Set (padicInertiaSubgroup p))) (h : padicInertiaSubgroup p)
    (hh : ∀ z ∈ fixSet U, h • z = z) : h ∈ U := by
  let U0 : Subgroup (padicAbsGaloisGroup p) := U.map (padicInertiaSubgroup p).subtype
  have hUc : IsClosed (U : Set (padicInertiaSubgroup p)) := Subgroup.isClosed_of_isOpen U hU
  have hU0c : IsClosed (U0 : Set (padicAbsGaloisGroup p)) := by
    rw [Subgroup.coe_map, Subgroup.coe_subtype]
    exact (padicInertiaSubgroup_closed p).isClosedMap_subtype_val _ hUc
  have key := InfiniteGalois.fixingSubgroup_fixedField (⟨U0, hU0c⟩ : ClosedSubgroup (padicAbsGaloisGroup p))
  have hmem : (h : padicAbsGaloisGroup p) ∈ (IntermediateField.fixedField U0).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro a ha
    rw [IntermediateField.mem_fixedField_iff] at ha
    have hz : (a : ℂ_[p]) ∈ fixSet U := by
      intro u hu
      rw [re_smul_coe, padicAbsGalois_smul_coe, ha (u : padicAbsGaloisGroup p) ⟨u, hu, rfl⟩]
    have h1 := hh _ hz
    rw [re_smul_coe, padicAbsGalois_smul_coe] at h1
    exact padicAlgCl_coe_injective h1
  have hmem' : (h : padicAbsGaloisGroup p) ∈ U0 := by
    have := key ▸ hmem
    exact this
  obtain ⟨u, hu, hue⟩ := Subgroup.mem_map.1 hmem'
  have : u = h := Subtype.ext hue
  rw [← this]; exact hu

end AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction

end
