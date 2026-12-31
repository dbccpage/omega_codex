import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.ShapeStatements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BlockValuations
open ArtinGalois.Fam ArtinGalois.Fam.InertHeckePolyShape
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

section join
variable {B : Base} {D : Datum B} (A : F0 D)

lemma gl_fin_one_mul_entry (x y : GL (Fin 1) (Ql B.p)) : (x * y).val 0 0 = x.val 0 0 * y.val 0 0 := by
  simp [Units.val_mul, Matrix.mul_apply]

lemma psiEta00 (η : A.Wax →* (Ql B.p)ˣ) (g : AbsGaloisRat) :
    (A.psiEta η g).val 0 0 = (A.ψ g).val 0 0 * (η (A.xi g) : Ql B.p) := by
  unfold F0.psiEta
  rw [gl_fin_one_mul_entry]
  simp [Matrix.scalar_apply]

lemma psi_mul {g h : AbsGaloisRat} (hg : g ∈ Gal (D.kF ⊔ A.M)) (hh : h ∈ Gal (D.kF ⊔ A.M)) :
    (A.ψ g).val 0 0 * (A.ψ h).val 0 0 = (A.ψ (g * h)).val 0 0 := by
  rw [A.rep.1 g hg h hh, gl_fin_one_mul_entry]

lemma xi_mul {g h : AbsGaloisRat} (hg : g ∈ Gal (D.kF ⊔ A.M)) (hh : h ∈ Gal (D.kF ⊔ A.M)) :
    A.xi (g * h) = A.xi g * A.xi h := by
  unfold F0.xi
  rw [A.isW.hom g hg h hh]
  rfl

lemma eta_mul (η : A.Wax →* (Ql B.p)ˣ) {g h : AbsGaloisRat} (hg : g ∈ Gal (D.kF ⊔ A.M)) (hh : h ∈ Gal (D.kF ⊔ A.M)) :
    (η (A.xi g) : Ql B.p) * η (A.xi h) = η (A.xi (g * h)) := by
  rw [xi_mul A hg hh, map_mul, Units.val_mul]

lemma pair_prod {f : AbsGaloisRat} (bl : Blk A f⁻¹) (k : Fin B.b) :
    (A.t (bl.x k))⁻¹ * f⁻¹ * A.t (bl.y k) * ((A.t (bl.y k))⁻¹ * f⁻¹ * A.t (bl.x k)) =
      (A.t (bl.x k))⁻¹ * f ^ (-2 : ℤ) * A.t (bl.x k) := by
  have : f ^ (-2 : ℤ) = f⁻¹ * f⁻¹ := by
    rw [zpow_neg, zpow_two, mul_inv_rev]
  rw [this]; group

lemma psp_eq {f : AbsGaloisRat} (bl : Blk A f⁻¹) (k : Fin B.b) :
    psp A bl k = (A.ψ ((A.t (bl.x k))⁻¹ * f ^ (-2 : ℤ) * A.t (bl.x k))).val 0 0 := by
  unfold psp
  rw [psi_mul A (bl.hxy k) (bl.hyx k), pair_prod]

lemma etp_eq_character_conj_zpow {f : AbsGaloisRat} (bl : Blk A f⁻¹) (η : A.Wax →* (Ql B.p)ˣ) (k : Fin B.b) :
    etp A bl η k = (η (A.xi ((A.t (bl.x k))⁻¹ * f ^ (-2 : ℤ) * A.t (bl.x k))) : Ql B.p) := by
  unfold etp
  rw [eta_mul A η (bl.hxy k) (bl.hyx k), pair_prod]

lemma mem_sq {f : AbsGaloisRat} (bl : Blk A f⁻¹) (k : Fin B.b) :
    (A.t (bl.x k))⁻¹ * f ^ (-2 : ℤ) * A.t (bl.x k) ∈ Gal (D.kF ⊔ A.M) := by
  rw [← pair_prod]
  exact mul_mem (bl.hxy k) (bl.hyx k)

end join


lemma cof_p {K : Fld} [NumberField K] (p : ℕ) [hp : Fact p.Prime] :
    ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, (p : 𝓞 K) ∉ w.asIdeal := by
  have hne : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.out.ne_zero
  refine (Ideal.finite_factors hne).subset ?_
  intro w hw
  have h : (p : 𝓞 K) ∈ w.asIdeal := by simpa using hw
  show w.asIdeal ∣ Ideal.span {(p : 𝓞 K)}
  rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
  exact h

end ArtinGaloisProofs.BlockValuations
