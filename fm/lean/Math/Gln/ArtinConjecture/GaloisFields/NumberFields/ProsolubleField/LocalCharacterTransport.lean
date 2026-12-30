import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.ConjugatePrimes
import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.CountableFieldPairs

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data NumberField
open scoped Pointwise

noncomputable section
namespace ArtinGaloisProofs.b1_omega

theorem add_zero_one {F' : Fld} {l : ℕ} {ψ : AbsGaloisRat → ZMod l} (hadd : ∀ a ∈ Gal F', ∀ b ∈ Gal F', ψ (a * b) = ψ a + ψ b) :
    ψ 1 = 0 := by
  have := hadd 1 (one_mem _) 1 (one_mem _)
  simp only [mul_one] at this
  exact left_eq_add.mp this

theorem add_conj {F' : Fld} {l : ℕ} {ψ : AbsGaloisRat → ZMod l} (hadd : ∀ a ∈ Gal F', ∀ b ∈ Gal F', ψ (a * b) = ψ a + ψ b)
    {a x : AbsGaloisRat} (ha : a ∈ Gal F') (hx : x ∈ Gal F') : ψ (a * x * a⁻¹) = ψ x := by
  have h1 := add_zero_one hadd
  have hinv : ψ a⁻¹ = -ψ a := by
    have := hadd a ha a⁻¹ (inv_mem ha)
    rw [mul_inv_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  rw [hadd _ (mul_mem ha hx) _ (inv_mem ha), hadd _ ha _ hx, hinv]
  ring

theorem Dec_conj {R : Ideal Zb} {a x : AbsGaloisRat} (hx : x ∈ DecompositionGroupAt R) : a * x * a⁻¹ ∈ DecompositionGroupAt (a • R) := by
  show (a * x * a⁻¹) • (a • R) = a • R
  rw [← mul_smul, inv_mul_cancel_right, mul_smul]
  have : x • R = R := hx
  rw [this]

theorem LocChar_move {l : ℕ} {F' : Fld} {P R : Ideal Zb} {a : AbsGaloisRat} (ha : a ∈ Gal F') (hPR : P = a • R)
    {χ : AbsGaloisRat → ZMod l} (h : LocChar l F' P χ) : LocChar l F' R (fun x => χ (a * x * a⁻¹)) := by
  obtain ⟨hadd, F1, hfd1, hcont⟩ := h
  have hmem : ∀ x ∈ DecompositionGroupAt R ⊓ Gal F', a * x * a⁻¹ ∈ DecompositionGroupAt P ⊓ Gal F' := fun x hx => by
    obtain ⟨hx1, hx2⟩ := Subgroup.mem_inf.mp hx
    exact Subgroup.mem_inf.mpr ⟨hPR ▸ Dec_conj hx1, mul_mem (mul_mem ha hx2) (inv_mem ha)⟩
  refine ⟨fun x hx y hy => ?_, RelativeGaloisClosure ⊥ F1, finiteDimensional_galoisClosure ⊥ F1, fun x hx h hh => ?_⟩
  · have : a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) := by group
    simp only [this]
    exact hadd _ (hmem x hx) _ (hmem y hy)
  · have hS : Stab ⊥ (RelativeGaloisClosure ⊥ F1) := stable_galoisClosure ⊥ F1
    have hbot : a ∈ Gal (⊥ : Fld) := mem_Gal.mpr fun z hz => by
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
      exact a.commutes q
    obtain ⟨hh1, hh2⟩ := Subgroup.mem_inf.mp hh
    have h1 : a * h * a⁻¹ ∈ Gal F1 := Gal_anti (le_galoisClosure ⊥ F1) (Gal_conj hS hbot hh2)
    have : a * (x * h) * a⁻¹ = (a * x * a⁻¹) * (a * h * a⁻¹) := by group
    simp only [this]
    exact hcont _ (hmem x hx) _ (Subgroup.mem_inf.mpr ⟨hmem h hh1, h1⟩)

theorem sol_move {l : ℕ} {F' : Fld} {P R : Ideal Zb} {a : AbsGaloisRat} (ha : a ∈ Gal F') (hPR : P = a • R)
    {χ ψ : AbsGaloisRat → ZMod l} (hadd : ∀ x ∈ Gal F', ∀ y ∈ Gal F', ψ (x * y) = ψ x + ψ y)
    (h : ∀ g ∈ DecompositionGroupAt R ⊓ Gal F', ψ g = χ (a * g * a⁻¹)) : ∀ g ∈ DecompositionGroupAt P ⊓ Gal F', ψ g = χ g := by
  intro g hg
  obtain ⟨hg1, hg2⟩ := Subgroup.mem_inf.mp hg
  have hg' : a⁻¹ * g * a⁻¹⁻¹ ∈ DecompositionGroupAt R ⊓ Gal F' := by
    refine Subgroup.mem_inf.mpr ⟨?_, mul_mem (mul_mem (inv_mem ha) hg2) (inv_mem (inv_mem ha))⟩
    have := Dec_conj (a := a⁻¹) (R := P) hg1
    rw [hPR, ← mul_smul, inv_mul_cancel, one_smul] at this
    exact this
  have := h _ hg'
  rw [add_conj hadd (inv_mem ha) hg2] at this
  rw [this]
  congr 1
  group

end ArtinGaloisProofs.b1_omega
