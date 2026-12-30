import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.CosetRepresentatives
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.LocalInductionOfCharacter
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep Ine)
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ)

def fE (g : AbsGaloisRat) : Ql B.p := (A.psiEta η g).val 0 0

theorem fE_eq_psi_mul_eta (g : AbsGaloisRat) : fE A η g = (A.ψ g).val 0 0 * (η (A.xi g) : Ql B.p) := by
  simp [fE, F0.psiEta, Matrix.mul_apply]

theorem gl_fin_one_val_mul (X Y : GL (Fin 1) (Ql B.p)) : (X * Y).val 0 0 = X.val 0 0 * Y.val 0 0 := by
  simp [Matrix.mul_apply]

theorem gl_fin_one_val_ne_zero (X : GL (Fin 1) (Ql B.p)) : X.val 0 0 ≠ 0 := by
  intro h
  have hd : X.val.det = X.val 0 0 := Matrix.det_unique _
  have hu : IsUnit X.val.det := (Matrix.isUnit_iff_isUnit_det _).1 X.isUnit
  rw [hd, h] at hu
  exact not_isUnit_zero hu

theorem fE_mul_of_mem_gal {x y : AbsGaloisRat} (hx : x ∈ Gal (D.kF ⊔ A.M)) (hy : y ∈ Gal (D.kF ⊔ A.M)) :
    fE A η (x * y) = fE A η x * fE A η y := by
  rw [fE_eq_psi_mul_eta, fE_eq_psi_mul_eta, fE_eq_psi_mul_eta, A.rep.1 x hx y hy, gl_fin_one_val_mul]
  have hxi : A.xi (x * y) = A.xi x * A.xi y := by
    unfold F0.xi; rw [A.isW.hom x hx y hy]; rfl
  rw [hxi, map_mul, Units.val_mul]
  ring

theorem fE_ne_zero (g : AbsGaloisRat) : fE A η g ≠ 0 := gl_fin_one_val_ne_zero _

theorem auxFamily_one : fE A η 1 = 1 := by
  have h := fE_mul_of_mem_gal A η (Subgroup.one_mem _) (Subgroup.one_mem _)
  rw [mul_one] at h
  have h0 := fE_ne_zero A η 1
  have : fE A η 1 * (fE A η 1 - 1) = 0 := by rw [mul_sub, ← h]; ring
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h0)

def InducedCharacterMatrix (g : AbsGaloisRat) : Matrix (Fin B.p) (Fin B.p) (Ql B.p) := fun a b =>
  if (A.t a)⁻¹ * g * A.t b ∈ Gal (D.kF ⊔ A.M) then fE A η ((A.t a)⁻¹ * g * A.t b) else 0

theorem col_ex {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) (b : Fin B.p) : ∃ a, (A.t a)⁻¹ * g * A.t b ∈ Gal (D.kF ⊔ A.M) := by
  obtain ⟨a, ha⟩ := (cosets_kF A).2.2 (g * A.t b) (mul_mem hg (t_mem_gal_kF A b))
  exact ⟨a, by rwa [mul_assoc]⟩

theorem col_uniq {g : AbsGaloisRat} {a a' b : Fin B.p} (h : (A.t a)⁻¹ * g * A.t b ∈ Gal (D.kF ⊔ A.M))
    (h' : (A.t a')⁻¹ * g * A.t b ∈ Gal (D.kF ⊔ A.M)) : a = a' := by
  apply (cosets_kF A).2.1
  have := mul_mem h (inv_mem h')
  convert this using 1
  group

theorem Am_mul {g h : AbsGaloisRat} (hh : h ∈ Gal D.kF) : InducedCharacterMatrix A η (g * h) = InducedCharacterMatrix A η g * InducedCharacterMatrix A η h := by
  ext a b
  rw [Matrix.mul_apply]
  obtain ⟨c, hc⟩ := col_ex A hh b
  rw [Finset.sum_eq_single c]
  · simp only [InducedCharacterMatrix]
    rw [if_pos hc]
    have e : (A.t a)⁻¹ * (g * h) * A.t b = ((A.t a)⁻¹ * g * A.t c) * ((A.t c)⁻¹ * h * A.t b) := by group
    by_cases hx : (A.t a)⁻¹ * g * A.t c ∈ Gal (D.kF ⊔ A.M)
    · rw [if_pos hx, e, if_pos (mul_mem hx hc), fE_mul_of_mem_gal A η hx hc]
    · rw [if_neg hx, zero_mul, if_neg]
      intro hgh
      apply hx
      have := mul_mem hgh (inv_mem hc)
      convert this using 1
      group
  · intro c' _ hc'
    simp only [InducedCharacterMatrix]
    rw [if_neg (fun h2 => hc' (col_uniq A h2 hc)), mul_zero]
  · intro h; exact absurd (Finset.mem_univ c) h

theorem Am_one : InducedCharacterMatrix A η 1 = 1 := by
  ext a b
  simp only [InducedCharacterMatrix, mul_one]
  by_cases hab : a = b
  · subst hab
    rw [inv_mul_cancel, if_pos (Subgroup.one_mem _), auxFamily_one, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hab, if_neg (fun h => hab ((cosets_kF A).2.1 a b h))]

theorem Am_isUnit {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) : IsUnit (InducedCharacterMatrix A η g) := by
  have h := Am_mul A η (g := g) (h := g⁻¹) (inv_mem hg)
  rw [mul_inv_cancel, Am_one] at h
  exact (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse h.symm)

theorem indRep_val {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) :
    (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) g).val = InducedCharacterMatrix A η g := by
  unfold ArtinGalois.Data.IndRep
  simp only
  split_ifs with h
  · rfl
  · exact absurd (Am_isUnit A η hg) h

end ArtinGaloisProofs.LocalInductionOfCharacter
