import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemTheorems
set_option autoImplicit false
open DworkFamily.St
noncomputable section
namespace ArtinGaloisProofs.rk_cyc

theorem gal_le {A A' : Fld} (h : A ≤ A') : Gal A' ≤ Gal A := IntermediateField.fixingSubgroup_le h

theorem apply_eq_self_of_mem_gal₃ {A : Fld} {g : AbsGaloisRat} (hg : g ∈ Gal A) : ∀ x ∈ A, g x = x := fun x hx =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx

theorem cyc_of (A A' : Fld) [NumberField A'] (hAA : A ≤ A') (f : ℕ) [NeZero f]
    (ψ : ↥(Gal A) →* Multiplicative (ZMod f)) (hker : ∀ g : Gal A, ψ g = 1 ↔ (g : AbsGaloisRat) ∈ Gal A')
    (σ0 : Gal A) (hσ0 : ψ σ0 = Multiplicative.ofAdd 1) :
    ArtinGalois.Data.CycExt f A A' ∧ ∀ g : Gal A, ∃ m : ℕ, ((σ0 : AbsGaloisRat) ^ m)⁻¹ * g ∈ Gal A' := by
  have gen : ∀ g : Gal A, ψ (σ0 ^ (Multiplicative.toAdd (ψ g)).val) = ψ g := by
    intro g
    rw [map_pow, hσ0, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
  have hm : ∀ g : Gal A, ∃ m : ℕ, ((σ0 : AbsGaloisRat) ^ m)⁻¹ * g ∈ Gal A' := by
    intro g
    refine ⟨(Multiplicative.toAdd (ψ g)).val, ?_⟩
    have := (hker ((σ0 ^ (Multiplicative.toAdd (ψ g)).val)⁻¹ * g)).1 (by rw [map_mul, map_inv, gen, inv_mul_cancel])
    simpa using this
  have hsurj : Function.Surjective ψ := fun a => ⟨σ0 ^ (Multiplicative.toAdd a).val, by
    rw [map_pow, hσ0, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl⟩
  have hle : Gal A' ≤ Gal A := gal_le hAA
  have hsub : (Gal A').subgroupOf (Gal A) = ψ.ker := by
    ext g; rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, hker]
  have hrel : (Gal A').relIndex (Gal A) = f := by
    rw [Subgroup.relIndex, hsub, Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj).toEquiv]
    simp
  refine ⟨⟨hAA, inferInstance, ?_, ?_, ⟨σ0, σ0.2, fun g hg => ?_⟩⟩, hm⟩
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, IntermediateField.finrank_eq_fixingSubgroup_index]
    have := Subgroup.relIndex_mul_index hle
    rw [hrel] at this
    exact this.symm
  · intro g hg x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup A']
    rw [IntermediateField.mem_fixedField_iff]
    intro h hh
    have hhA : h ∈ Gal A := hle hh
    have hc : g⁻¹ * h * g ∈ Gal A' := by
      have := (hker (⟨g, hg⟩⁻¹ * ⟨h, hhA⟩ * ⟨g, hg⟩)).1 (by
        rw [map_mul, map_mul, map_inv, (hker ⟨h, hhA⟩).2 hh, mul_one, inv_mul_cancel])
      simpa using this
    have := apply_eq_self_of_mem_gal₃ hc x hx
    have e : h (g x) = g ((g⁻¹ * h * g) x) := by
      show h (g x) = g (g⁻¹ (h (g x)))
      show h (g x) = (g * g⁻¹) (h (g x))
      rw [mul_inv_cancel]; rfl
    rw [e, this]
  · obtain ⟨m, hm'⟩ := hm ⟨g, hg⟩
    refine ⟨m, fun x hx => ?_⟩
    have := apply_eq_self_of_mem_gal₃ hm' x hx
    have e : g x = ((σ0 : AbsGaloisRat) ^ m) ((((σ0 : AbsGaloisRat) ^ m)⁻¹ * g) x) := by
      show g x = (((σ0 : AbsGaloisRat) ^ m) * ((σ0 : AbsGaloisRat) ^ m)⁻¹) (g x)
      rw [mul_inv_cancel]; rfl
    rw [e, this]

end ArtinGaloisProofs.rk_cyc
