import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityCover.SeparablePart

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE IntermediateField

variable {K : Type} [Field K]

theorem key_fixed_field_properties {p : ℕ} (hp : p.Prime) [CharP K p] (H : Subgroup (GK K)) (hHn : H.Normal)
    (hO : IsOpen (H : Set (GK K))) :
    ∃ (F0 : Set (Cl K)) (T : Finset (Cl K)),
      (∀ t ∈ T, IsSeparable K t) ∧ (∀ t ∈ T, t ∈ F0) ∧
      (∀ S : Subfield (Cl K), Set.range (algebraMap K (Cl K)) ⊆ S → (T : Set (Cl K)) ⊆ S → F0 ⊆ S) ∧
      (∀ s : GK K, (∀ y ∈ F0, s y = y) ↔ s ∈ H) ∧
      (∀ s : GK K, ∀ y ∈ F0, s y ∈ F0) := by
  obtain ⟨E, hfin, hnorm, hE⟩ := exists_finite_normal_fixing_le_of_isOpen H hO
  set Es := E ⊓ separableClosure K (Cl K) with hEsdef
  haveI := hnorm
  haveI := hfin
  haveI : Normal K Es := inferInstanceAs (Normal K ↥(E ⊓ separableClosure K (Cl K)))
  haveI : FiniteDimensional K Es :=
    FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : Es ≤ E)).toLinearMap
      (IntermediateField.inclusion (inf_le_left : Es ≤ E)).injective
  have hEs : ∀ s : GK K, (∀ x ∈ Es, s x = x) → s ∈ H := fun s hs => hE s (fixes_of_fixes_inf_separableClosure₃ hp E s hs)
  let r : GK K →* (Es ≃ₐ[K] Es) := AlgEquiv.restrictNormalHom Es
  have hr : ∀ (s : GK K) (x : Es), ((r s x : Es) : Cl K) = s (x : Cl K) := fun s x =>
    AlgEquiv.restrictNormalHom_apply Es s x
  let Hb := H.map r
  let F0 := fixedField Hb
  haveI : FiniteDimensional K F0 :=
    FiniteDimensional.of_injective F0.val.toLinearMap Subtype.val_injective
  let φ : F0 →ₐ[K] Cl K := Es.val.comp F0.val
  have hφ : ∀ z : F0, φ z = ((z : Es) : Cl K) := fun _ => rfl
  let b := Module.finBasis K F0
  refine ⟨Set.range φ, Finset.univ.image (fun i => φ (b i)), ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    have h1 : φ (b i) ∈ separableClosure K (Cl K) := (IntermediateField.mem_inf.1 (b i : Es).2).2
    exact (mem_separableClosure_iff).1 h1
  · intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨b i, rfl⟩
  · intro S h1 h2 y hy
    obtain ⟨z, rfl⟩ := hy
    rw [← b.sum_repr z, map_sum]
    refine Subfield.sum_mem _ fun i _ => ?_
    rw [map_smul, Algebra.smul_def]
    exact S.mul_mem (h1 ⟨_, rfl⟩) (h2 (by simp))
  · intro s
    constructor
    · intro hs
      have hfix : r s ∈ (fixedField Hb).fixingSubgroup := by
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        apply Subtype.ext
        rw [hr]
        exact hs _ ⟨⟨x, hx⟩, rfl⟩
      rw [IntermediateField.fixingSubgroup_fixedField] at hfix
      obtain ⟨h, hH, hrh⟩ := Subgroup.mem_map.1 hfix
      have h1 : r (h⁻¹ * s) = 1 := by rw [map_mul, map_inv, hrh, inv_mul_cancel]
      have h2 : h⁻¹ * s ∈ H := hEs _ fun x hx => by
        have := hr (h⁻¹ * s) ⟨x, hx⟩
        rw [h1] at this
        exact this.symm
      have := H.mul_mem hH h2
      rwa [mul_inv_cancel_left] at this
    · rintro hs _ ⟨z, rfl⟩
      have hz := (mem_fixedField_iff Hb (z : Es)).1 z.2 (r s) (Subgroup.mem_map_of_mem r hs)
      rw [hφ, ← hr, hz]
  · rintro s _ ⟨z, rfl⟩
    have hmem : r s (z : Es) ∈ F0 := by
      rw [mem_fixedField_iff]
      intro f hf
      obtain ⟨h, hH, rfl⟩ := Subgroup.mem_map.1 hf
      have hc : s⁻¹ * h * s ∈ H := by
        have := hHn.conj_mem h hH s⁻¹
        rwa [inv_inv] at this
      have hz := (mem_fixedField_iff Hb (z : Es)).1 z.2 (r (s⁻¹ * h * s))
        (Subgroup.mem_map_of_mem r hc)
      rw [← AlgEquiv.mul_apply, ← map_mul]
      rw [show h * s = s * (s⁻¹ * h * s) by group, map_mul, AlgEquiv.mul_apply, hz]
    exact ⟨⟨r s (z : Es), hmem⟩, by rw [hφ, hφ, hr]⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
