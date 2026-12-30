import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.BlockCoordinates
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertHeckePolyShape
open ArtinGalois.Fam ArtinGalois.Fam.InertHeckePolyShape
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
variable {B : Base} {D : Datum B} (A : F0 D)

theorem charpoly_blk (c : Coef B) {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) (hω : A.ω g = -1) :
    (A.InducedAxisMatrix c g).charpolyRev = (1 - C (A.InducedAxisMatrix c g (blk A hg hω).z (blk A hg hω).z) * X) *
      ∏ k, (1 - C (A.InducedAxisMatrix c g ((blk A hg hω).x k) ((blk A hg hω).y k) *
        A.InducedAxisMatrix c g ((blk A hg hω).y k) ((blk A hg hω).x k)) * X ^ 2) := by
  set e := Equiv.ofBijective (phi A g) (phi_bij A g)
  have hs : (1 - (X : (A.AxisIwasawaAlgebra c)[X]) • (A.InducedAxisMatrix c g).map C).submatrix e e =
      1 - (X : (A.AxisIwasawaAlgebra c)[X]) • ((A.InducedAxisMatrix c g).submatrix (phi A g) (phi A g)).map C := by
    ext u u'
    simp [Matrix.one_apply, e, (phi_inj A g).eq_iff]
  rw [Matrix.charpolyRev, ← Matrix.det_submatrix_equiv_self e, hs]
  refine det_blk _ fun u u' hu => ?_
  simp only [Matrix.submatrix_apply, F0.InducedAxisMatrix]
  rw [if_neg (fun h => hu ((mem_phi A hg hω u u').1 h))]

theorem ev_entry (c : Coef B) (hc : A.ValIn c) {η : A.Wax →* (Ql B.p)ˣ} {e : A.AxisIwasawaAlgebra c →+* Ql B.p} (he : A.EvI η e)
    {g : AbsGaloisRat} {a b : Fin B.p} (h : (A.t a)⁻¹ * g * A.t b ∈ Gal (D.kF ⊔ A.M)) :
    e (A.InducedAxisMatrix c g a b) = (A.ψ ((A.t a)⁻¹ * g * A.t b)).val 0 0 * η (A.xi ((A.t a)⁻¹ * g * A.t b)) := by
  simp only [F0.InducedAxisMatrix, if_pos h, map_mul, he.1, he.2, F0.psiIntegral, dif_pos (hc _ h)]

theorem ψ_ne (g : AbsGaloisRat) : (A.ψ g).val 0 0 ≠ 0 := by
  intro h
  have := (A.ψ g).isUnit
  have h' : (A.ψ g).val default default = 0 := h
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique, h'] at this
  exact not_isUnit_zero this

theorem psp_ne {g : AbsGaloisRat} (bl : Blk A g) (k : Fin B.b) : psp A bl k ≠ 0 :=
  mul_ne_zero (ψ_ne A _) (ψ_ne A _)

theorem etp_ne_zero {g : AbsGaloisRat} (bl : Blk A g) (η : A.Wax →* (Ql B.p)ˣ) (k : Fin B.b) : etp A bl η k ≠ 0 :=
  mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)

theorem v_pow {E : Subfield (Ql B.p)} {v : Ql B.p → ℤ} (hv : ∀ a ∈ E, ∀ b ∈ E, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b)
    {a b : Ql B.p} (ha : a ∈ E) (hb : b ∈ E) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (n : ℕ) :
    v (a * b ^ n) = v a + n * v b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, hv _ (mul_mem ha (pow_mem hb n)) _ hb (mul_ne_zero ha0 (pow_ne_zero _ hb0)) hb0, ih]
    push_cast; ring

theorem v_sq {E : Subfield (Ql B.p)} {v : Ql B.p → ℤ} (hv : ∀ a ∈ E, ∀ b ∈ E, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b)
    {z : Ql B.p} (hz : z ∈ E) (hz0 : z ≠ 0) : Even (v (z ^ 2)) := by
  rw [sq, hv _ hz _ hz hz0 hz0]; exact ⟨_, rfl⟩

end ArtinGaloisProofs.InertHeckePolyShape
