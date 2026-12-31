import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.GaloisSubfield

noncomputable section

namespace PadicSections
namespace G
namespace FixedFieldOpenNormal

open IntermediateField Polynomial SeparableFixedElements SeparablePowerGalois

set_option linter.unusedSectionVars false

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed L] [Algebra.IsAlgebraic k L]

def SeparableFixedField₃ (Nk : Subgroup (L ≃ₐ[k] L)) : IntermediateField k L :=
  separableClosure k L ⊓ fixedField Nk

theorem mem_EN_iff_isSeparable_and_fixed {Nk : Subgroup (L ≃ₐ[k] L)} {x : L} :
    x ∈ SeparableFixedField₃ Nk ↔ IsSeparable k x ∧ ∀ σ ∈ Nk, σ x = x := by
  unfold SeparableFixedField₃
  rw [IntermediateField.mem_inf, mem_separableClosure_iff, IntermediateField.mem_fixedField_iff]

theorem EN_le_E1 (p : ℕ) [ExpChar k p] [ExpChar L p] (Nk : Subgroup (L ≃ₐ[k] L)) (S : Set L)
    (hS : ∀ σ : L ≃ₐ[k] L, (∀ s ∈ S, σ s = s) → σ ∈ Nk) : SeparableFixedField₃ Nk ≤ E1 (k := k) S := by
  intro x hx
  obtain ⟨h1, h2⟩ := mem_EN_iff_isSeparable_and_fixed.mp hx
  exact sepFix _ x h1 fun σ hσ => h2 σ (hS σ (E1_fix p S σ hσ))

theorem normal_EN_of_normal_subgroup (Nk : Subgroup (L ≃ₐ[k] L)) [Nk.Normal] : Normal k (SeparableFixedField₃ Nk) := by
  have : IsAlgClosure k L := ⟨inferInstance, inferInstance⟩
  rw [normal_iff_forall_map_le']
  rintro σ _ ⟨x, hx, rfl⟩
  obtain ⟨h1, h2⟩ := mem_EN_iff_isSeparable_and_fixed.mp hx
  show (σ : L →ₐ[k] L) x ∈ SeparableFixedField₃ Nk
  refine mem_EN_iff_isSeparable_and_fixed.mpr ⟨?_, ?_⟩
  · simpa [IsSeparable, minpoly.algEquiv_eq] using h1
  · intro n hn
    have hc : σ⁻¹ * n * σ⁻¹⁻¹ ∈ Nk := ‹Nk.Normal›.conj_mem n hn σ⁻¹
    have h3 := h2 _ hc
    rw [inv_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv] at h3
    have h4 := congrArg σ h3
    rw [AlgEquiv.apply_symm_apply] at h4
    exact h4

theorem finiteDimensional_EN_of_finite (p : ℕ) [ExpChar k p] [ExpChar L p] (Nk : Subgroup (L ≃ₐ[k] L)) (S : Set L)
    (hSf : S.Finite) (hS : ∀ σ : L ≃ₐ[k] L, (∀ s ∈ S, σ s = s) → σ ∈ Nk) :
    FiniteDimensional k (SeparableFixedField₃ Nk) := by
  have := E1_fd (k := k) S hSf
  exact FiniteDimensional.of_injective (IntermediateField.inclusion (EN_le_E1 p Nk S hS)).toLinearMap
    (fun a b h => Subtype.ext (congrArg Subtype.val h :))

theorem isGalois_EN_of_normal_subgroup (Nk : Subgroup (L ≃ₐ[k] L)) [Nk.Normal] : IsGalois k (SeparableFixedField₃ Nk) := by
  have hsep : Algebra.IsSeparable k (SeparableFixedField₃ Nk) := (le_separableClosure_iff k L _).mp inf_le_left
  exact isGalois_iff.mpr ⟨hsep, normal_EN_of_normal_subgroup Nk⟩

theorem mem_of_fixes_EN (p : ℕ) [ExpChar k p] [ExpChar L p] (Nk : Subgroup (L ≃ₐ[k] L)) (S : Set L)
    (hSf : S.Finite) (hS : ∀ σ : L ≃ₐ[k] L, (∀ s ∈ S, σ s = s) → σ ∈ Nk)
    (σ : L ≃ₐ[k] L) (hσ : ∀ x ∈ SeparableFixedField₃ Nk, σ x = x) : σ ∈ Nk := by
  have : IsAlgClosure k L := ⟨inferInstance, inferInstance⟩
  have := E1_fd (k := k) S hSf
  have := E1_galois (k := k) S
  set F1 := E1 (k := k) S
  let ρ := AlgEquiv.restrictNormalHom (F := k) (K₁ := L) F1
  have hρ : ∀ (g : L ≃ₐ[k] L) (y : F1), ((ρ g y : F1) : L) = g y := fun g y =>
    AlgEquiv.restrictNormal_commutes g F1 y
  set H := Nk.map ρ
  have hK : ∀ y ∈ fixedField H, ((y : F1) : L) ∈ SeparableFixedField₃ Nk := by
    intro y hy
    refine mem_EN_iff_isSeparable_and_fixed.mpr ⟨?_, ?_⟩
    · exact IsSeparable.map F1.val Subtype.val_injective (Algebra.IsSeparable.isSeparable k y)
    · intro n hn
      have := (IntermediateField.mem_fixedField_iff H y).mp hy (ρ n) ⟨n, hn, rfl⟩
      rw [← hρ n y, this]
  have h1 : ρ σ ∈ H := by
    rw [← IntermediateField.fixingSubgroup_fixedField H]
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    apply Subtype.ext
    rw [hρ]
    exact hσ _ (hK y hy)
  obtain ⟨n, hn, hnσ⟩ := h1
  have h2 : n⁻¹ * σ ∈ Nk := by
    apply hS
    apply E1_fix p S
    intro e he
    have h3 := congrArg (fun g : F1 ≃ₐ[k] F1 => ((g ⟨e, he⟩ : F1) : L)) hnσ
    simp only [hρ] at h3
    rw [AlgEquiv.mul_apply, ← h3, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  have := Nk.mul_mem hn h2
  rwa [mul_inv_cancel_left] at this

end FixedFieldOpenNormal
end G
end PadicSections
