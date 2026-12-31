import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.HeckePolysInterpolate
open ArtinGalois.Fam ArtinGalois.Fam.HeckePolysInterpolate
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

theorem charpolyRev_coeff {R : Type} [CommRing R] [Nontrivial R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    M.charpolyRev.coeff n = (-1) ^ n * M.det := by
  rw [← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
    Polynomial.revAt_le le_rfl, Nat.sub_self, Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, ← mul_assoc,
    ← pow_add, Even.neg_one_pow ⟨n, rfl⟩, one_mul]

theorem natDegree_coeff_prod_one_sub_C_mul_X {R : Type} [CommRing R] (s : Multiset R) :
    ((s.map fun t => 1 - C t * X).prod).natDegree ≤ Multiset.card s ∧
    ((s.map fun t => 1 - C t * X).prod).coeff (Multiset.card s) = (-1) ^ Multiset.card s * s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons t s ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    set Q := (s.map fun t => 1 - C t * X).prod
    have hl : (1 - C t * X : R[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    refine ⟨(natDegree_mul_le).trans (by omega), ?_⟩
    have hz : Q.coeff (Multiset.card s + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [sub_mul, one_mul, coeff_sub, hz, mul_assoc, coeff_C_mul, coeff_X_mul, h2]
    ring

theorem fin_coeff {R : Type} [CommRing R] {n : ℕ} (a : Fin n → R) :
    (∏ i, (1 - C (a i) * X)).coeff n = (-1) ^ n * ∏ i, a i := by
  have h := (natDegree_coeff_prod_one_sub_C_mul_X (Finset.univ.val.map a)).2
  simp only [Multiset.map_map, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at h
  rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod]
  simpa [Function.comp_def] using h

theorem hp_coeff (B : Base) (a : Multiset ℂ) :
    (hp B a).coeff (Multiset.card a) = (-1) ^ Multiset.card a * B.iC.symm a.prod := by
  have h := (natDegree_coeff_prod_one_sub_C_mul_X (a.map B.iC.symm)).2
  rw [Multiset.map_map, Multiset.card_map] at h
  unfold hp
  rw [show (a.map fun z => 1 - C (B.iC.symm z) * X) = a.map ((fun t => 1 - C t * X) ∘ B.iC.symm) from rfl, h,
    map_multiset_prod]

section ind
variable {B : Base} {D : Datum B} (A : F0 D) (c : Coef B)

theorem mem_gal_K_sup_of_mem_of_mem {g : AbsGaloisRat} (hK : g ∈ Gal D.K) (hH : g ∈ Gal (D.kF ⊔ A.M)) : g ∈ Gal (D.K ⊔ A.M) := by
  unfold DworkFamily.St.Gal at *
  rw [IntermediateField.fixingSubgroup_sup] at hH ⊢
  exact ⟨hK, hH.2⟩

theorem gal_K_sup_le_gal_kF_sup : Gal (D.K ⊔ A.M) ≤ Gal (D.kF ⊔ A.M) :=
  IntermediateField.fixingSubgroup_antitone (sup_le_sup_right (kF_le D) _)

theorem psi_mul {a b : AbsGaloisRat} (ha : a ∈ Gal (D.kF ⊔ A.M)) (hb : b ∈ Gal (D.kF ⊔ A.M)) :
    (A.ψ (a * b)).val 0 0 = (A.ψ a).val 0 0 * (A.ψ b).val 0 0 := by
  rw [A.rep.1 a ha b hb, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]

theorem u_mul (hV : A.ValIn c) {a b : AbsGaloisRat} (ha : a ∈ Gal (D.kF ⊔ A.M)) (hb : b ∈ Gal (D.kF ⊔ A.M)) :
    algebraMap c.O (A.AxisIwasawaAlgebra c) (A.psiIntegral c (a * b)) * ArtinSoluble.Iwasawa.of c.O (A.xi (a * b)) =
      (algebraMap c.O (A.AxisIwasawaAlgebra c) (A.psiIntegral c a) * ArtinSoluble.Iwasawa.of c.O (A.xi a)) *
      (algebraMap c.O (A.AxisIwasawaAlgebra c) (A.psiIntegral c b) * ArtinSoluble.Iwasawa.of c.O (A.xi b)) := by
  have h1 : A.psiIntegral c (a * b) = A.psiIntegral c a * A.psiIntegral c b := by
    unfold F0.psiIntegral
    rw [dif_pos (hV _ (mul_mem ha hb)), dif_pos (hV _ ha), dif_pos (hV _ hb)]
    exact Subtype.ext (psi_mul A ha hb)
  have h2 : A.xi (a * b) = A.xi a * A.xi b := by
    unfold F0.xi; rw [A.isW.hom a ha b hb]; rfl
  rw [h1, h2, map_mul, map_mul]; ring

theorem induced_axis_mul_of_valIn (hV : A.ValIn c) {g h : AbsGaloisRat} (hg : g ∈ Gal D.K) (_hh : h ∈ Gal D.K) :
    A.InducedAxisMatrix c (g * h) = A.InducedAxisMatrix c g * A.InducedAxisMatrix c h := by
  ext x z
  rw [Matrix.mul_apply]
  have tK := A.cos.1
  obtain ⟨y0, hy0⟩ := A.cos.2.2 (g⁻¹ * A.t x) (mul_mem (inv_mem hg) (tK x))
  have hy0' : (A.t x)⁻¹ * g * A.t y0 ∈ Gal (D.kF ⊔ A.M) := by
    have := inv_mem hy0
    rw [show ((A.t y0)⁻¹ * (g⁻¹ * A.t x))⁻¹ = (A.t x)⁻¹ * g * A.t y0 by group] at this
    exact gal_K_sup_le_gal_kF_sup A this
  rw [Finset.sum_eq_single y0]
  · unfold F0.InducedAxisMatrix
    by_cases h2 : (A.t y0)⁻¹ * h * A.t z ∈ Gal (D.kF ⊔ A.M)
    · have h3 : (A.t x)⁻¹ * (g * h) * A.t z ∈ Gal (D.kF ⊔ A.M) := by
        have := mul_mem hy0' h2
        rwa [show (A.t x)⁻¹ * g * A.t y0 * ((A.t y0)⁻¹ * h * A.t z) = (A.t x)⁻¹ * (g * h) * A.t z by group]
          at this
      rw [if_pos h3, if_pos hy0', if_pos h2, ← u_mul A c hV hy0' h2]
      rw [show (A.t x)⁻¹ * g * A.t y0 * ((A.t y0)⁻¹ * h * A.t z) = (A.t x)⁻¹ * (g * h) * A.t z by group]
    · have h3 : (A.t x)⁻¹ * (g * h) * A.t z ∉ Gal (D.kF ⊔ A.M) := fun h3 => h2 (by
        have := mul_mem (inv_mem hy0') h3
        rwa [show ((A.t x)⁻¹ * g * A.t y0)⁻¹ * ((A.t x)⁻¹ * (g * h) * A.t z) = (A.t y0)⁻¹ * h * A.t z by group]
          at this)
      rw [if_neg h3, if_neg h2, mul_zero]
  · intro y _ hy
    unfold F0.InducedAxisMatrix
    rw [if_neg, zero_mul]
    intro hy'
    apply hy
    refine (A.cos.2.1 y0 y (mem_gal_K_sup_of_mem_of_mem A ?_ ?_)).symm
    · exact mul_mem (inv_mem (tK y0)) (tK y)
    · have := mul_mem (inv_mem hy0') hy'
      rwa [show ((A.t x)⁻¹ * g * A.t y0)⁻¹ * ((A.t x)⁻¹ * g * A.t y) = (A.t y0)⁻¹ * A.t y by group] at this
  · intro h; exact absurd (Finset.mem_univ _) h

theorem induced_axis_one_of_valIn (hV : A.ValIn c) : A.InducedAxisMatrix c 1 = 1 := by
  have tK := A.cos.1
  have hH : (1 : AbsGaloisRat) ∈ Gal (D.kF ⊔ A.M) := one_mem _
  have hψ : A.ψ 1 = 1 := by
    have := A.rep.1 1 hH 1 hH
    rw [one_mul] at this
    exact (mul_eq_left.1 this.symm)
  have ha : A.a 1 = 0 := by
    have := A.isW.hom 1 hH 1 hH
    rw [one_mul] at this
    exact (add_eq_left.1 this.symm)
  ext x y
  unfold F0.InducedAxisMatrix
  by_cases hxy : x = y
  · subst hxy
    rw [Matrix.one_apply_eq, mul_one, inv_mul_cancel, if_pos hH]
    have h1 : A.psiIntegral c 1 = 1 := by
      unfold F0.psiIntegral
      rw [dif_pos (hV _ hH)]
      exact Subtype.ext (by simp [hψ])
    have h2 : A.xi 1 = 1 := by unfold F0.xi; rw [ha]; rfl
    rw [h1, h2, map_one, map_one, one_mul]
  · rw [Matrix.one_apply_ne hxy, if_neg]
    intro h
    rw [mul_one] at h
    exact hxy (A.cos.2.1 x y (mem_gal_K_sup_of_mem_of_mem A (mul_mem (inv_mem (tK x)) (tK y)) h))

end ind

section ind2
variable {B : Base} {D : Datum B} (A : F0 D) (c : Coef B)

theorem indRep_val (hV : A.ValIn c) {η : A.Wax →* (Ql B.p)ˣ} {e : A.AxisIwasawaAlgebra c →+* Ql B.p} (he : A.EvI η e) {g : AbsGaloisRat}
    (hg : g ∈ Gal D.K) : (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) g).val = (A.InducedAxisMatrix c g).map e := by
  have hraw : (fun a b => if (A.t a)⁻¹ * g * A.t b ∈ Gal (D.kF ⊔ A.M) then
      (A.psiEta η ((A.t a)⁻¹ * g * A.t b)).val 0 0 else 0 : Matrix (Fin B.p) (Fin B.p) (Ql B.p)) =
      (A.InducedAxisMatrix c g).map e := by
    ext a b
    simp only [Matrix.map_apply]
    unfold F0.InducedAxisMatrix
    split_ifs with h
    · rw [map_mul, he.1, he.2]
      unfold F0.psiIntegral F0.psiEta
      rw [dif_pos (hV _ h), Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]
      simp
    · rw [map_zero]
  have hU : IsUnit ((A.InducedAxisMatrix c g).map e) := by
    have h1 : (A.InducedAxisMatrix c g).map e * (A.InducedAxisMatrix c g⁻¹).map e = 1 := by
      rw [← Matrix.map_mul, ← induced_axis_mul_of_valIn A c hV hg (inv_mem hg), mul_inv_cancel, induced_axis_one_of_valIn A c hV, Matrix.map_one _ (map_zero e) (map_one e)]
    exact (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse h1)
  unfold ArtinGalois.Data.IndRep
  simp only
  rw [hraw, dif_pos hU]
  rfl

theorem ev_one (B : Base) {D : Datum B} (A : F0 D) (c : Coef B) :
    ∃ e : A.AxisIwasawaAlgebra c →+* Ql B.p, A.EvI 1 e := by
  refine ⟨(Oof B c.Ep).subtype.comp (ArtinSoluble.Iwasawa.aug c.O A.Wax).toRingHom, fun o => ?_, fun g => ?_⟩
  · simp [AlgHom.commutes]
  · simp [ArtinSoluble.Iwasawa.aug_of]

end ind2

end ArtinGaloisProofs.HeckePolysInterpolate
