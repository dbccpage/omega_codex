import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.Statement
import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.UnramifiedParameters
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.BlockCoordinates
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedCharacter.Continuity
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.CharacterPoint
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedParameterAlgebra
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
open ArtinGalois.Fam
variable {B : Base} {D : Datum B}

theorem eta_near {dW : ℕ} (η : Multiplicative (Fin dW → ℤ_[B.p]) →* (Ql B.p)ˣ) (hη : IsOfFinOrder η)
    (y : Multiplicative (Fin dW → ℤ_[B.p])) : ‖(η y : Ql B.p) - 1‖ < 1 := by
  obtain ⟨m, m0, hm⟩ := hη.exists_pow_eq_one
  obtain ⟨s, m', hm', hme⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0.ne' B.p B.fp.out.ne_one
  have hu : IsUnit (m' : ℤ_[B.p]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => hm' ?_)
    have h' : ‖((m' : ℤ) : ℤ_[B.p])‖ < 1 := by exact_mod_cast h
    exact Int.natCast_dvd_natCast.1 (PadicInt.norm_int_lt_one_iff_dvd _ |>.1 h')
  obtain ⟨y', rfl⟩ : ∃ y', y = y' ^ m' := by
    refine ⟨Multiplicative.ofAdd ((↑hu.unit⁻¹ : ℤ_[B.p]) • Multiplicative.toAdd y), Multiplicative.toAdd.injective ?_⟩
    rw [toAdd_pow, toAdd_ofAdd]
    ext i
    simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
    rw [IsUnit.mul_val_inv hu, one_mul]
  have h1 : ((η (y' ^ m') : (Ql B.p)ˣ) : Ql B.p) ^ (B.p ^ s) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← pow_mul, mul_comm, ← hme, map_pow, ← MonoidHom.pow_apply, hm]
    simp
  have hn : ‖((η (y' ^ m') : (Ql B.p)ˣ) : Ql B.p)‖ = 1 := by
    have := congrArg norm h1
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ B.fp.out.ne_zero)).1 this
  refine ArtinGaloisProofs.F8R_S.norm_sub_one_lt hn.le s ?_
  rw [h1, sub_self, norm_zero]
  exact zero_lt_one

theorem near_norm {x : Ql B.p} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := (1 : Ql B.p)) (by rw [norm_one]; exact h.ne)
  rwa [sub_add_cancel, norm_one, max_eq_right h.le] at this

theorem near_mul {x y : Ql B.p} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) : ‖x * y - 1‖ < 1 := by
  have e : x * y - 1 = (x - 1) * y + (y - 1) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hy)
  rw [norm_mul, near_norm hy, mul_one]
  exact hx

theorem near_inv {x : Ql B.p} (hx : ‖x - 1‖ < 1) : ‖x⁻¹ - 1‖ < 1 := by
  have h1 := near_norm hx
  have x0 : x ≠ 0 := fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1
  have e : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp; ring
  rw [e, norm_mul, norm_neg, norm_inv, h1, inv_one, mul_one]
  exact hx

theorem near_sqrt {c : Ql B.p} (hc : ‖c - 1‖ < 1) : ∃ s : Ql B.p, s ^ 2 = c ∧ ‖s - 1‖ < 1 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  have e : (s - 1) * (s + 1) = c - 1 := by rw [← hs]; ring
  by_cases h : ‖s - 1‖ < 1
  · exact ⟨s, hs, h⟩
  · refine ⟨-s, by rw [neg_sq, hs], ?_⟩
    rw [show -s - 1 = -(s + 1) by ring, norm_neg]
    by_contra h2
    have h3 : (1 : ℝ) ≤ ‖(s - 1) * (s + 1)‖ := by
      rw [norm_mul]; exact one_le_mul_of_one_le_of_one_le (not_lt.1 h) (not_lt.1 h2)
    rw [e] at h3
    exact absurd hc (not_lt.2 h3)

theorem ent_near (A : F0 D) {η : A.Wax →* (Ql B.p)ˣ} (hη : IsOfFinOrder η) {g : AbsGaloisRat}
    (hg : g ∈ Gal (D.kF ⊔ A.M)) : ‖DescentLocalParameters.ent A η g - 1‖ < 1 := by
  rw [DescentLocalParameters.ent_eq]
  exact near_mul (A.prop g hg) (eta_near η hη _)

theorem pol_refl (A : F0 D) {η : A.Wax →* (Ql B.p)ˣ} (hη : IsOfFinOrder η) {g : AbsGaloisRat} (hg : g ∈ Gal D.K)
    (hω : A.ω g = -1) : ∃ (c0 : Ql B.p) (s : Fin B.b → Ql B.p), ‖c0 - 1‖ < 1 ∧ (∀ k, ‖s k - 1‖ < 1) ∧
      A.Pol η g = (1 - C c0 * X) * ∏ k, ((1 - C (s k) * X) * (1 - C (-(s k)) * X)) := by
  have hk : g ∈ Gal D.kF := ArtinGaloisProofs.F8E_8a.K_kF hg
  set bl := ArtinGaloisProofs.InertHeckePolyShape.blk A hk hω
  have hc : ∀ k, ‖DescentLocalParameters.mat A η g (bl.x k) (bl.y k) * DescentLocalParameters.mat A η g (bl.y k) (bl.x k) - 1‖ < 1 := fun k => by
    simp only [DescentLocalParameters.mat, if_pos (bl.hxy k), if_pos (bl.hyx k)]
    exact near_mul (ent_near A hη (bl.hxy k)) (ent_near A hη (bl.hyx k))
  choose s hs hs1 using fun k => near_sqrt (hc k)
  refine ⟨DescentLocalParameters.mat A η g bl.z bl.z, s, ?_, hs1, ?_⟩
  · simp only [DescentLocalParameters.mat, if_pos bl.hz]
    exact ent_near A hη bl.hz
  · show (DescentLocalParameters.inducedCharacterRep A η g).val.charpolyRev = _
    rw [DescentLocalParameters.rho_val A η hg]
    have e : ∀ k, (1 - C (s k) * X) * (1 - C (-(s k)) * X) =
        1 - C (DescentLocalParameters.mat A η g (bl.x k) (bl.y k) * DescentLocalParameters.mat A η g (bl.y k) (bl.x k)) * X ^ 2 := fun k => by
      rw [← hs k, map_neg, map_pow]; ring
    simp only [e]
    set p := Equiv.ofBijective (InertHeckePolyShape.phi A g) (InertHeckePolyShape.phi_bij A g)
    have hsub : (1 - (X : (Ql B.p)[X]) • (DescentLocalParameters.mat A η g).map C).submatrix p p =
        1 - (X : (Ql B.p)[X]) • ((DescentLocalParameters.mat A η g).submatrix (InertHeckePolyShape.phi A g) (InertHeckePolyShape.phi A g)).map C := by
      ext u u'
      simp [Matrix.one_apply, p, (InertHeckePolyShape.phi_inj A g).eq_iff]
    rw [Matrix.charpolyRev, ← Matrix.det_submatrix_equiv_self p, hsub]
    refine InertHeckePolyShape.det_blk _ fun u u' hu => ?_
    simp only [Matrix.submatrix_apply, DescentLocalParameters.mat]
    rw [if_neg (fun h => hu ((InertHeckePolyShape.mem_phi A hk hω u u').1 h))]

theorem roots_eq {L : Type} [Field L] [IsAlgClosed L] {n : ℕ} (M : Matrix (Fin n) (Fin n) L) (v : Fin n → L)
    (h : M.charpolyRev = ∏ j, (1 - C (v j) * X)) : M.charpoly.roots = (Finset.univ : Finset (Fin n)).val.map v := by
  set Q := (((Finset.univ : Finset (Fin n)).val.map v).map fun r => X - C r).prod with hQ
  have hd : Q.natDegree = n := by
    rw [hQ, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; simp
  have hr : Q.reverse = M.charpoly.reverse := by
    rw [Matrix.reverse_charpoly, h, hQ, reverse_prod, Multiset.map_map]
    rfl
  have e : M.charpoly = Q := by
    rw [Polynomial.reverse, Polynomial.reverse, hd, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hr
    ext k
    have := congrArg (fun q => Polynomial.coeff q (Polynomial.revAt n k)) hr
    simp only [coeff_reflect, Polynomial.revAt_invol] at this
    exact this.symm
  rw [e, hQ, Polynomial.roots_multiset_prod_X_sub_C]

theorem roots_refl (A : F0 D) {η : A.Wax →* (Ql B.p)ˣ} (hη : IsOfFinOrder η) {g : AbsGaloisRat} (hg : g ∈ Gal D.K)
    (hω : A.ω g = -1) : ∃ v : Fin D.N → Ql B.p, (∀ j, j.val < B.b + 1 → ‖v j - 1‖ < 1) ∧
      (∀ j, B.b + 1 ≤ j.val → ‖v j + 1‖ < 1) ∧ A.Pol η g = ∏ j, (1 - C (v j) * X) := by
  obtain ⟨c0, s, h0, hs, hP⟩ := pol_refl A hη hg hω
  have hN : B.b + 1 + B.b = D.N := by
    show B.b + 1 + B.b = B.p
    have := B.hp
    omega
  let e : Fin (B.b + 1) ⊕ Fin B.b ≃ Fin D.N := finSumFinEquiv.trans (finCongr hN)
  let w : Fin (B.b + 1) ⊕ Fin B.b → Ql B.p := Sum.elim (Fin.cons c0 s) (fun k => -(s k))
  refine ⟨fun j => w (e.symm j), fun j hj => ?_, fun j hj => ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := e.surjective j
    simp only [Equiv.symm_apply_apply]
    rcases u with a | a
    · refine Fin.cases ?_ (fun k => ?_) a
      · simpa [w] using h0
      · simpa [w] using hs k
    · exfalso
      simp [e] at hj
      omega
  · obtain ⟨u, rfl⟩ := e.surjective j
    simp only [Equiv.symm_apply_apply]
    rcases u with a | a
    · exfalso
      have := a.2
      simp [e] at hj
      omega
    · show ‖-(s a) + 1‖ < 1
      rw [neg_add_eq_sub, norm_sub_rev]
      exact hs a
  · rw [Equiv.prod_comp e.symm (fun u => 1 - C (w u) * X), Fintype.prod_sum_type, Fin.prod_univ_succ, hP,
      Finset.prod_mul_distrib, mul_assoc]
    simp [w]

end ArtinGaloisProofs.UnramifiedParameterAlgebra
