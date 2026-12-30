import Gln.ArtinConjecture.GaloisFields.Statements.Families.PointOfForm
import Gln.ArtinConjecture.GaloisFields.Families.EigenSystemBounds.CharacterValueField
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f6_kt3
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem exists_satake_of_isForm {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsForm n χ φ) (w : PlaceOutsideLevel D n) :
    ∃ a, HasSatakeParameters₂ w.1 φ a := by
  obtain ⟨-, ψ, hψ, hne, a, ha⟩ := hF.2.2.2.1 w.1 w.2
  exact ⟨a, ψ, hψ, hne, ha⟩

theorem heckeAlgebra_ringHom_ext₂ {n : ℕ} {L : Type} [Field L] (f f' : AbstractLevelHeckeAlgebra D c n →+* L)
    (hS : f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) = f'.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))
    (hT : ∀ (w : PlaceOutsideLevel D n) (i : ℕ), 0 < i → i ≤ D.N → f (T D c n w i) = f' (T D c n w i)) : f = f' := by
  have hl : ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N),
      f (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j)))) = f' (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j)))) := by
    intro w j
    have h := hT w (j.val + 1) (Nat.succ_pos _) j.2
    simpa [T, Nat.succ_pos, Nat.succ_le_iff, j.2] using h
  have hr : ∀ w : PlaceOutsideLevel D n, f (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w))) = f' (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w))) := by
    intro w
    have h1 : AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, lastIndex₂ D))) * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)) = 1 := by
      show Ideal.Quotient.mk (heckeRelationIdeal D c n) _ * Ideal.Quotient.mk (heckeRelationIdeal D c n) _ = Ideal.Quotient.mk (heckeRelationIdeal D c n) 1
      rw [← map_mul, Ideal.Quotient.eq]
      exact Ideal.subset_span ⟨w, rfl⟩
    have e := congrArg f h1
    have e' := congrArg f' h1
    rw [map_mul, map_one] at e e'
    rw [hl] at e
    exact (left_inv_eq_right_inv (by rw [mul_comm]; exact e') e).symm
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun s => ?_) fun g => ?_)
  · exact RingHom.congr_fun hS s
  · rcases g with ⟨w, j⟩ | w
    · exact hl w j
    · exact hr w

end ArtinGaloisProofs.f6_kt3

theorem ArtinGalois.Fam.formPointUnique_holds : ArtinGalois.Fam.FormPointUnique := by
  intro B D c n χ φ f f' hF _ h h'
  refine ArtinGaloisProofs.f6_kt3.heckeAlgebra_ringHom_ext₂ f f' (ArtinGaloisProofs.ComplexRankBound.characterEvaluation_unique₂ χ h.1 h'.1) fun w i hi hN => ?_
  obtain ⟨a, ha⟩ := ArtinGaloisProofs.f6_kt3.exists_satake_of_isForm hF w
  rw [h.2 w i a hi hN ha, h'.2 w i a hi hN ha]
