import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Group
import Mathlib.Algebra.BigOperators.Ring.Finset
set_option autoImplicit false
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.OmegaSignIdentity
open Equiv

section fib
variable {S : Type} [Fintype S] [DecidableEq S] (pT pR : S → Prop)

abbrev PermFixingOutside (p : S → Prop) : Type := {f : Perm S // ∀ a, ¬p a → f a = a}

instance fintype_fixed_prod (p p' : S → Prop) : Fintype (PermFixingOutside p × PermFixingOutside p') := inferInstance

theorem perm_inv_apply_of_apply_eq {f : Perm S} {a b : S} (h : f b = a) : f⁻¹ a = b := Equiv.Perm.inv_eq_iff_eq.2 h.symm

def fibEq (h₀ : PermFixingOutside pT) (k₀ : PermFixingOutside pR) :
    {hk : PermFixingOutside pT × PermFixingOutside pR // hk.1.1 * hk.2.1 = h₀.1 * k₀.1} ≃ PermFixingOutside (fun a => pT a ∧ pR a) where
  toFun hk := ⟨h₀.1⁻¹ * hk.1.1.1, by
    intro a ha
    have h2 : hk.1.1.1 * hk.1.2.1 = h₀.1 * k₀.1 := hk.2
    have e : h₀.1⁻¹ * hk.1.1.1 = k₀.1 * hk.1.2.1⁻¹ := by
      calc h₀.1⁻¹ * hk.1.1.1 = h₀.1⁻¹ * (hk.1.1.1 * hk.1.2.1) * hk.1.2.1⁻¹ := by group
        _ = h₀.1⁻¹ * (h₀.1 * k₀.1) * hk.1.2.1⁻¹ := by rw [h2]
        _ = k₀.1 * hk.1.2.1⁻¹ := by group
    rcases not_and_or.1 ha with h | h
    · show h₀.1⁻¹ (hk.1.1.1 a) = a
      rw [hk.1.1.2 a h]; exact perm_inv_apply_of_apply_eq (h₀.2 a h)
    · rw [e]; show k₀.1 (hk.1.2.1⁻¹ a) = a
      rw [perm_inv_apply_of_apply_eq (hk.1.2.2 a h), k₀.2 a h]⟩
  invFun j := ⟨(⟨h₀.1 * j.1, fun a ha => by
      show h₀.1 (j.1 a) = a
      rw [j.2 a (fun h => ha h.1), h₀.2 a ha]⟩,
    ⟨j.1⁻¹ * k₀.1, fun a ha => by
      show j.1⁻¹ (k₀.1 a) = a
      rw [k₀.2 a ha]; exact perm_inv_apply_of_apply_eq (j.2 a (fun h => ha h.2))⟩), by
      show h₀.1 * j.1 * (j.1⁻¹ * k₀.1) = h₀.1 * k₀.1
      group⟩
  left_inv hk := by
    obtain ⟨⟨h, k⟩, hhk⟩ := hk
    apply Subtype.ext
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show h₀.1 * (h₀.1⁻¹ * h.1) = h.1
      group
    · show (h₀.1⁻¹ * h.1)⁻¹ * k₀.1 = k.1
      have hhk' : h.1 * k.1 = h₀.1 * k₀.1 := hhk
      have : k₀.1 = h₀.1⁻¹ * (h.1 * k.1) := by rw [hhk']; group
      rw [this]; group
  right_inv j := by
    apply Subtype.ext
    show h₀.1⁻¹ * (h₀.1 * j.1) = j.1
    group

theorem card_fx_eq_factorial (p : S → Prop) : Fintype.card (PermFixingOutside p) = (Fintype.card (Subtype p)).factorial := by
  rw [← Fintype.card_perm]
  exact (Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm p)).symm

theorem card_fib (h₀ : PermFixingOutside pT) (k₀ : PermFixingOutside pR) :
    (Finset.univ.filter fun hk : PermFixingOutside pT × PermFixingOutside pR => hk.1.1 * hk.2.1 = h₀.1 * k₀.1).card =
      (Fintype.card {a // pT a ∧ pR a}).factorial := by
  rw [← Fintype.card_subtype, Fintype.card_congr (fibEq pT pR h₀ k₀)]
  convert card_fx_eq_factorial (fun a => pT a ∧ pR a)

theorem mem_prod (cov : ∀ a, pT a ∨ pR a) (y : Perm S) (hy : ∀ a, ¬pR a → pT (y a)) :
    ∃ h : PermFixingOutside pT, ∃ k : PermFixingOutside pR, h.1 * k.1 = y := by
  let e : {t : Subtype pT // ¬pR t.1} ≃ {t : Subtype pT // ∃ a, ¬pR a ∧ y a = t.1} :=
    { toFun := fun t => ⟨⟨y t.1.1, hy t.1.1 t.2⟩, t.1.1, t.2, rfl⟩
      invFun := fun t => ⟨⟨y.symm t.1.1, by
          obtain ⟨a, ha, hya⟩ := t.2
          rw [← hya, y.symm_apply_apply]; exact (cov a).resolve_right ha⟩, by
          obtain ⟨a, ha, hya⟩ := t.2
          show ¬pR (y.symm t.1.1)
          rw [← hya, y.symm_apply_apply]; exact ha⟩
      left_inv := fun t => by
        apply Subtype.ext; apply Subtype.ext; simp
      right_inv := fun t => by
        apply Subtype.ext; apply Subtype.ext; simp }
  let h0 : Perm S := Equiv.Perm.ofSubtype (Equiv.extendSubtype e)
  have hh : ∀ a, ¬pT a → h0 a = a := fun a ha => Equiv.Perm.ofSubtype_apply_of_not_mem _ ha
  have hy0 : ∀ a, ¬pR a → h0 a = y a := by
    intro a ha
    have hT : pT a := (cov a).resolve_right ha
    show Equiv.Perm.ofSubtype (Equiv.extendSubtype e) a = y a
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ hT, Equiv.extendSubtype_apply_of_mem e _ ha]
    rfl
  refine ⟨⟨h0, hh⟩, ⟨h0⁻¹ * y, fun a ha => ?_⟩, by simp⟩
  show h0⁻¹ (y a) = a
  exact perm_inv_apply_of_apply_eq (hy0 a ha)

theorem sum_prod_fx_eq_factorial_mul_sum {M : Type} [Semiring M] (cov : ∀ a, pT a ∨ pR a) (G : Perm S → M)
    (hG : ∀ y, G y ≠ 0 → ∀ a, ¬pR a → pT (y a)) :
    ∑ hk : PermFixingOutside pT × PermFixingOutside pR, G (hk.1.1 * hk.2.1) =
      ((Fintype.card {a // pT a ∧ pR a}).factorial : M) * ∑ y, G y := by
  rw [Finset.sum_comp (fun y => G y) (fun hk : PermFixingOutside pT × PermFixingOutside pR => hk.1.1 * hk.2.1), Finset.mul_sum]
  have h1 : ∀ y ∈ Finset.univ.image (fun hk : PermFixingOutside pT × PermFixingOutside pR => hk.1.1 * hk.2.1),
      (Finset.univ.filter fun hk : PermFixingOutside pT × PermFixingOutside pR => hk.1.1 * hk.2.1 = y).card • G y =
        ((Fintype.card {a // pT a ∧ pR a}).factorial : M) * G y := by
    intro y hy
    obtain ⟨⟨h₀, k₀⟩, -, rfl⟩ := Finset.mem_image.1 hy
    rw [card_fib, nsmul_eq_mul]
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
  by_contra hne
  have hG' : G y ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
  obtain ⟨h, k, hk⟩ := mem_prod pT pR cov y (hG y hG')
  exact hy (Finset.mem_image.2 ⟨(h, k), Finset.mem_univ _, hk⟩)

end fib
end ArtinGaloisProofs.OmegaSignIdentity
