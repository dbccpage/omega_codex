import Gln.ArtinConjecture.GaloisFields.Families.GermRepresentation.ReversePolynomialMap
set_option autoImplicit false
set_option maxHeartbeats 800000
open Polynomial Module
noncomputable section
namespace ArtinGaloisProofs.GermInertiaProjector

section coprime
variable {T : Type} [CommRing T] [IsLocalRing T]

theorem map_residue_eq {S : Type} [CommRing S] (e : T ≃+* S) {H P : T[X]}
    (h : ∀ i, ¬ IsUnit ((H.map e.toRingHom - P.map e.toRingHom).coeff i)) :
    H.map (IsLocalRing.residue T) = P.map (IsLocalRing.residue T) := by
  ext i
  rw [coeff_map, coeff_map, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have := h i
  rwa [coeff_sub, coeff_map, coeff_map, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, ← map_sub,
    isUnit_map_iff] at this

theorem isCoprime_reverse {p b : ℕ} [CharP (IsLocalRing.ResidueField T) p] (hp : p.Prime) (hpb : p = 2 * b + 1)
    {Hp Hm : T[X]} (dp : Hp.natDegree = b + 1) (dm : Hm.natDegree = b)
    (rp : Hp.map (IsLocalRing.residue T) = (1 - C 1 * X) ^ (b + 1))
    (rm : Hm.map (IsLocalRing.residue T) = (1 - C (-1) * X) ^ b) :
    IsCoprime Hp.reverse Hm.reverse := by
  set r := IsLocalRing.residue T
  have hf : Hp.reverse.natDegree ≤ b + 1 := (reverse_natDegree_le _).trans dp.le
  have hg : Hm.reverse.natDegree ≤ b := (reverse_natDegree_le _).trans dm.le
  obtain ⟨u, v, -, -, huv⟩ := exists_mul_add_mul_eq_C_resultant Hp.reverse Hm.reverse hf hg (Or.inl (by omega))
  have hres : r (resultant Hp.reverse Hm.reverse (b + 1) b) ≠ 0 := by
    rw [← resultant_map_map, reverse_map_of r dp, reverse_map_of r dm, rp, rm, reflect_one_sub_pow,
      reflect_one_sub_pow, resultant_X_sub_C_pow_left _ _ _ _ (by rw [natDegree_pow, natDegree_X_sub_C, mul_one])]
    simp only [eval_pow, eval_sub, eval_X, eval_C]
    refine pow_ne_zero _ (pow_ne_zero _ ?_)
    rw [sub_neg_eq_add, show (1 : IsLocalRing.ResidueField T) + 1 = ((2 : ℕ) : IsLocalRing.ResidueField T) by norm_num,
      Ne, CharP.cast_eq_zero_iff _ p]
    intro h2
    have := Nat.le_of_dvd (by norm_num) h2
    have := hp.two_le
    omega
  obtain ⟨w, hw⟩ := ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 hres).exists_right_inv
  refine ⟨C w * u, C w * v, ?_⟩
  calc C w * u * Hp.reverse + C w * v * Hm.reverse = C w * (Hp.reverse * u + Hm.reverse * v) := by ring
    _ = 1 := by rw [huv, ← C_mul, mul_comm, hw, C_1]

theorem charpoly_eq {A : Type} [CommRing A] [Nontrivial A] {n b : ℕ} (hn : n = 2 * b + 1)
    (M : Matrix (Fin n) (Fin n) A) {P Q : A[X]} (hP : P.natDegree ≤ b + 1) (hQ : Q.natDegree ≤ b)
    (h : P * Q = M.charpolyRev) : M.charpoly = reflect (b + 1) P * reflect b Q := by
  have h1 : M.charpolyRev = reflect n M.charpoly := by
    rw [← Matrix.reverse_charpoly, reverse, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [← reflect_mul _ _ hP hQ, h, h1, show b + 1 + b = n by omega, reflect_reflect]

theorem natDegree_reflect_of_unit {A : Type} [CommRing A] [Nontrivial A] {Q : A[X]} {b : ℕ} (hQ : Q.natDegree ≤ b)
    (h0 : IsUnit (Q.coeff 0)) : (reflect b Q).natDegree = b := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    rw [coeff_reflect, revAt_eq_self_of_lt hi]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self]
    exact h0.ne_zero

end coprime

end ArtinGaloisProofs.GermInertiaProjector
