import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.PadicRank
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphisms.IndexTwoExtension

set_option autoImplicit false

open DworkFamily.St (Fld AbsGaloisRat Gal Qb)
open ArtinGalois.Data (sqrtF)

noncomputable section
namespace ArtinGaloisProofs.AnticyclotomicConjugation

open scoped Classical

lemma conj_mem {c x : AbsGaloisRat} {a : ℚ} (ha : a < 0) (hc : RegularReciprocity.St.IsComplexConjugationElement c) (hx : x ∈ Gal (sqrtF a)) :
    c * x * c⁻¹ ∈ Gal (sqrtF a) := by
  have hcH := ArtinGaloisProofs.IndexTwoHomExtension.cc_out hc ha
  rw [inv_eq_of_mul_eq_one_left (ArtinGaloisProofs.DihedralCharacterConstruction.cc_sq_cc hc)]
  exact ArtinGaloisProofs.IndexTwoHomExtension.mul_out ha
    (fun h => hcH (by simpa using (Gal (sqrtF a)).mul_mem h (inv_mem hx))) hcH

lemma antiCyc_of (hni : ArtinGalois.BNodes21.NonInv) : ArtinGalois.BNodes16.AntiCyc := by
  intro p _ a ha hsq
  obtain ⟨mu, c0, h0, hadd, hcont, hc0, hh0, hne⟩ := hni p a ha hsq
  set H := Gal (sqrtF a) with hH
  have hcc : c0 * c0 = 1 := ArtinGaloisProofs.DihedralCharacterConstruction.cc_sq_cc hc0
  have hconj : ∀ x ∈ H, c0 * x * c0⁻¹ ∈ H := fun x hx => conj_mem ha hc0 hx
  let lam : AbsGaloisRat → ℚ_[p] := fun x => mu x - mu (c0 * x * c0⁻¹)
  have op_add₂ : ∀ x ∈ H, ∀ y ∈ H, lam (x * y) = lam x + lam y := by
    intro x hx y hy
    have e : c0 * (x * y) * c0⁻¹ = (c0 * x * c0⁻¹) * (c0 * y * c0⁻¹) := by group
    simp only [lam, hadd x hx y hy, e, hadd _ (hconj x hx) _ (hconj y hy)]
    ring
  refine ⟨lam, op_add₂, ?_, ⟨h0, hh0, ?_⟩, fun c hc h hh => ?_⟩
  · exact hcont.sub (hcont.comp
      ((continuous_const.mul continuous_id).mul continuous_const).continuousOn hconj)
  · exact sub_ne_zero.2 (Ne.symm hne)
  · have hci : c0⁻¹ = c0 := inv_eq_of_mul_eq_one_left hcc
    have hk0 : c0 * c ∈ H :=
      ArtinGaloisProofs.IndexTwoHomExtension.mul_out ha (ArtinGaloisProofs.IndexTwoHomExtension.cc_out hc0 ha) (ArtinGaloisProofs.IndexTwoHomExtension.cc_out hc ha)
    obtain ⟨k, hk, rfl⟩ : ∃ k ∈ H, c = c0 * k :=
      ⟨c0 * c, hk0, by rw [← mul_assoc, hcc, one_mul]⟩
    have hki : k⁻¹ ∈ H := inv_mem hk
    have l1 : lam (1 : AbsGaloisRat) = 0 := by
      have := op_add₂ 1 H.one_mem 1 H.one_mem
      rw [one_mul] at this
      linear_combination -this
    have l2 : lam (k * h * k⁻¹) = lam h := by
      have := op_add₂ k hk k⁻¹ hki
      rw [mul_inv_cancel, l1] at this
      rw [op_add₂ _ (H.mul_mem hk hh) _ hki, op_add₂ k hk h hh]
      linear_combination -this
    have e : c0 * k * h * (c0 * k)⁻¹ = c0 * (k * h * k⁻¹) * c0⁻¹ := by group
    have e2 : ∀ x : AbsGaloisRat, c0 * (c0 * x * c0⁻¹) * c0⁻¹ = x := fun x => by
      rw [hci, ← mul_assoc, ← mul_assoc, hcc, one_mul, mul_assoc, hcc, mul_one]
    rw [e, ← l2]
    simp only [lam, e2, neg_sub]

end ArtinGaloisProofs.AnticyclotomicConjugation

theorem ArtinGalois.BNodes21.anticyclotomicOfNonInvariant_holds : ArtinGalois.BNodes21.AnticyclotomicOfNonInvariant := by
  unfold ArtinGalois.BNodes21.AnticyclotomicOfNonInvariant
  exact ArtinGaloisProofs.AnticyclotomicConjugation.antiCyc_of
