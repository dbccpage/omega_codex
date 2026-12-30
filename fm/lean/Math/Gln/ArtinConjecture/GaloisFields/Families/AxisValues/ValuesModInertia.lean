import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.FrobeniusPowerModInertia
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.HeckeCoefficientField
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob qN)

theorem glOne_entry_mul {R : Type*} [CommRing R] (M N : GL (Fin 1) R) : (M * N).val 0 0 = M.val 0 0 * N.val 0 0 := by
  simp [Matrix.mul_apply]

theorem glOne_entry_pow {R : Type*} [CommRing R] (M : GL (Fin 1) R) (s : ℕ) : (M ^ s).val 0 0 = M.val 0 0 ^ s := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ, glOne_entry_mul, ih, pow_succ]

theorem glOne_entry_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (M : GL (Fin 1) R) : M.val 0 0 ≠ 0 := by
  intro h
  have := glOne_entry_mul M M⁻¹
  rw [mul_inv_cancel, h, zero_mul] at this
  simp at this

variable {B : Base} {D : Datum B} (A : F0 D)

theorem scal_comm (u : (Ql B.p)ˣ) (M : GL (Fin 1) (Ql B.p)) :
    Units.map (Matrix.scalar (Fin 1)).toMonoidHom u * M = M * Units.map (Matrix.scalar (Fin 1)).toMonoidHom u := by
  apply Units.ext
  simp only [Units.val_mul, Units.coe_map]
  exact (Matrix.scalar_commute _ (fun r => Commute.all _ r) _).eq

theorem psiEta_00 (η : A.Wax →* (Ql B.p)ˣ) (g : AbsGaloisRat) :
    (A.psiEta η g).val 0 0 = (A.ψ g).val 0 0 * (η (A.xi g) : Ql B.p) := by
  rw [F0.psiEta, glOne_entry_mul]
  simp

theorem psiEta_one : A.psiEta 1 = A.ψ := by
  funext g
  simp [F0.psiEta]

theorem psiEta_mul (η : A.Wax →* (Ql B.p)ˣ) :
    ∀ a ∈ Gal (D.kF ⊔ A.M), ∀ b ∈ Gal (D.kF ⊔ A.M), A.psiEta η (a * b) = A.psiEta η a * A.psiEta η b := by
  intro a ha b hb
  have hx : A.xi (a * b) = A.xi a * A.xi b := by
    simp only [F0.xi, A.isW.hom a ha b hb, ofAdd_add]
  simp only [F0.psiEta, A.rep.1 a ha b hb, hx, map_mul]
  rw [mul_assoc, mul_assoc]
  congr 1
  rw [← mul_assoc, ← mul_assoc, scal_comm]

theorem psiEta_cont (η : A.Wax →* (Ql B.p)ˣ) (hη : A.Ari η) :
    ContinuousOn (fun g => ((A.psiEta η g : GL (Fin 1) (Ql B.p)) : Matrix (Fin 1) (Fin 1) (Ql B.p)))
      (Gal (D.kF ⊔ A.M)) := by
  have h1 : ContinuousOn (fun g => ((η (A.xi g) : (Ql B.p)ˣ) : Ql B.p)) (Gal (D.kF ⊔ A.M)) :=
    hη.1.comp_continuousOn (continuous_ofAdd.comp_continuousOn A.isW.cont)
  have h1' : ContinuousOn (fun g (_ : Fin 1) => ((η (A.xi g) : (Ql B.p)ˣ) : Ql B.p)) (Gal (D.kF ⊔ A.M)) :=
    continuousOn_pi.2 fun _ => h1
  have h2 : ContinuousOn (fun g => Matrix.diagonal fun _ : Fin 1 => ((η (A.xi g) : (Ql B.p)ˣ) : Ql B.p))
      (Gal (D.kF ⊔ A.M)) :=
    (continuous_id.matrix_diagonal).comp_continuousOn h1'
  have h3 := A.rep.2.mul h2
  refine h3.congr fun g _ => ?_
  simp [F0.psiEta, Matrix.scalar_apply]

theorem isRep_psiEta (η : A.Wax →* (Ql B.p)ˣ) (hη : A.Ari η) : DworkFamily.St.IsRep (D.kF ⊔ A.M) (A.psiEta η) :=
  ⟨psiEta_mul A η, psiEta_cont A η hη⟩

theorem psiEta_id (η : A.Wax →* (Ql B.p)ˣ) : A.psiEta η 1 = 1 := by
  have h := psiEta_mul A η 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  exact (mul_eq_left.1 h.symm)

def rhoL (η : A.Wax →* (Ql B.p)ˣ) : Gal (D.kF ⊔ A.M) →* GL (Fin 1) (Ql B.p) where
  toFun g := A.psiEta η g.1
  map_one' := psiEta_id A η
  map_mul' a b := psiEta_mul A η a.1 a.2 b.1 b.2

theorem psiEta_inv_00 (η : A.Wax →* (Ql B.p)ˣ) {g : AbsGaloisRat} (hg : g ∈ Gal (D.kF ⊔ A.M)) :
    (A.psiEta η g⁻¹).val 0 0 = ((A.psiEta η g).val 0 0)⁻¹ := by
  have h := psiEta_mul A η g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, psiEta_id] at h
  have h2 := congrArg (fun M : GL (Fin 1) (Ql B.p) => M.val 0 0) h
  simp only [glOne_entry_mul] at h2
  simp at h2
  exact eq_inv_of_mul_eq_one_right h2.symm

theorem part2 (η : A.Wax →* (Ql B.p)ˣ) (E : Subfield (Ql B.p))
    (hE : ∀ (P : Ideal Zb) (f : AbsGaloisRat), P.IsMaximal → (B.p : Zb) ∉ P → IsFrob (D.kF ⊔ A.M) P f →
      (A.psiEta η f⁻¹).val 0 0 ∈ E)
    (P : Ideal Zb) (hP : P.IsMaximal) (hp : (B.p : Zb) ∉ P) (f' : AbsGaloisRat) (hf' : IsFrob (D.kF ⊔ A.M) P f') (s : ℕ)
    (g : AbsGaloisRat) (hg : g ∈ Gal (D.kF ⊔ A.M)) (hi : g * (f' ^ s)⁻¹ ∈ DworkFamily.St.Ine P) :
    (A.psiEta η g).val 0 0 ∈ E := by
  have hfs : f' ^ s ∈ Gal (D.kF ⊔ A.M) := pow_mem hf'.1 s
  have hu : A.psiEta η (g * (f' ^ s)⁻¹) = 1 :=
    psiEta_unr A η P hP hp _ (Subgroup.mem_inf.2 ⟨hi, mul_mem hg (inv_mem hfs)⟩)
  have hgs : g = g * (f' ^ s)⁻¹ * f' ^ s := by group
  have hpow : A.psiEta η (f' ^ s) = A.psiEta η f' ^ s := by
    have := map_pow (rhoL A η) ⟨f', hf'.1⟩ s
    exact this
  rw [hgs, psiEta_mul A η _ (mul_mem hg (inv_mem hfs)) _ hfs, hu, one_mul, hpow, glOne_entry_pow]
  apply pow_mem
  have h1 := hE P f' hP hp hf'
  rw [psiEta_inv_00 A η hf'.1] at h1
  simpa using inv_mem h1

end ArtinGaloisProofs.HeckeCoefficientField
