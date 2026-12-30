import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FixedPointSeriesCongruence

open IntermediateField

variable {L A : Type} [Field L] [Field A] [Algebra L A] [IsAlgClosed A] [Algebra.IsAlgebraic L A]

theorem expChar_ringExpChar_of_algebra : ExpChar A (ringExpChar L) :=
  expChar_of_injective_algebraMap (algebraMap L A).injective _

theorem exists_pow_ringExpChar_mem_separableClosure (x : A) : ∃ n : ℕ, x ^ ringExpChar L ^ n ∈ separableClosure L A := by
  haveI : ExpChar (separableClosure L A) (ringExpChar L) :=
    expChar_of_injective_algebraMap (algebraMap L _).injective _
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure L A) (ringExpChar L) x
  exact ⟨n, hy ▸ y.2⟩

theorem apply_eq_self_of_apply_pow_ringExpChar {σ : A ≃ₐ[L] A} {x : A} (n : ℕ)
    (h : σ (x ^ ringExpChar L ^ n) = x ^ ringExpChar L ^ n) : σ x = x := by
  haveI := expChar_ringExpChar_of_algebra (L := L) (A := A)
  have h2 : (σ x - x) ^ ringExpChar L ^ n = 0 := by
    rw [sub_pow_expChar_pow, ← map_pow, h, sub_self]
  exact sub_eq_zero.1 (IsReduced.eq_zero _ ⟨_, h2⟩)

variable (U : Subgroup (A ≃ₐ[L] A))

theorem mem_open_subgroup_of_fixes_separable_fixedField (hU : IsOpen (U : Set (A ≃ₐ[L] A))) (σ : A ≃ₐ[L] A)
    (hσ : ∀ y ∈ fixedField U ⊓ separableClosure L A, σ y = y) : σ ∈ U := by
  haveI : IsAlgClosure L A := ⟨inferInstance, inferInstance⟩
  haveI : Normal L A := IsAlgClosure.normal L A
  obtain ⟨E, hEf, hEn, hEU⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal L A (U : Set _)).1 (hU.mem_nhds U.one_mem)
  let H : Subgroup (E ≃ₐ[L] E) := U.map (AlgEquiv.restrictNormalHom E)
  have hfix := IntermediateField.fixingSubgroup_fixedField H
  have h1 : AlgEquiv.restrictNormalHom E σ ∈ H := by
    rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hxU : (x : A) ∈ fixedField U := by
      rw [IntermediateField.mem_fixedField_iff]
      intro u hu
      have := hx _ (Subgroup.mem_map_of_mem _ hu)
      rw [← AlgEquiv.restrictNormalHom_apply E u x, this]
    obtain ⟨n, hn⟩ := exists_pow_ringExpChar_mem_separableClosure (L := L) (x : A)
    have hmem : (x : A) ^ ringExpChar L ^ n ∈ fixedField U ⊓ separableClosure L A :=
      ⟨pow_mem hxU _, hn⟩
    apply Subtype.ext
    rw [AlgEquiv.restrictNormalHom_apply]
    exact apply_eq_self_of_apply_pow_ringExpChar n (hσ _ hmem)
  obtain ⟨u, hu, hue⟩ := Subgroup.mem_map.1 h1
  have h2 : u⁻¹ * σ ∈ U := by
    apply hEU
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have := congrArg (fun f : E ≃ₐ[L] E => (f ⟨x, hx⟩ : A)) hue
    simp only [AlgEquiv.restrictNormalHom_apply] at this
    rw [AlgEquiv.mul_apply, ← this]
    exact u.symm_apply_apply x
  simpa using mul_mem hu h2

end FixedPointSeriesCongruence
end G
end PadicSections
