import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Identities
set_option autoImplicit false
open Polynomial Matrix
noncomputable section
namespace ArtinGaloisProofs.r15_3

section poly
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]

theorem natDegree_prod_rev_le (s : Finset ι) (α : ι → R) : (∏ i ∈ s, (1 - C (α i) * X)).natDegree ≤ s.card := by
  refine (natDegree_prod_le s _).trans ((Finset.sum_le_sum (g := fun _ => 1) fun i _ => ?_).trans_eq (by simp))
  exact (natDegree_sub_le _ _).trans (by simpa using (natDegree_C_mul_le _ _).trans natDegree_X_le)

theorem reflect_prod_rev (s : Finset ι) (α : ι → R) :
    reflect s.card (∏ i ∈ s, (1 - C (α i) * X)) = ∏ i ∈ s, (X - C (α i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reflect_one]
  | insert a s ha ih =>
    have h1 : (1 - C (α a) * X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simpa using (natDegree_C_mul_le _ _).trans natDegree_X_le)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm s.card 1,
      reflect_mul _ _ h1 (natDegree_prod_rev_le s α), ih]
    congr 1
    have hX : reflect 1 (X : R[X]) = 1 := by
      rw [← pow_one (X : R[X]), reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]
    rw [reflect_sub, reflect_one, pow_one, reflect_C_mul, hX, mul_one]

theorem isIntegral_root {T : Type} [CommRing T] [Algebra T R] {Q : T[X]} (h0 : Q.coeff 0 = 1)
    (hd : Q.natDegree ≤ Fintype.card ι) (α : ι → R) (h : Q.map (algebraMap T R) = ∏ i, (1 - C (α i) * X)) (i : ι) :
    IsIntegral T (α i) := by
  refine ⟨reflect (Fintype.card ι) Q, monic_of_natDegree_le_of_coeff_eq_one (Fintype.card ι) ?_ (by rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, h0]), ?_⟩
  · exact (natDegree_reflect_le).trans (max_le le_rfl hd)
  · rw [← eval_map, ← reflect_map, h, ← Finset.card_univ, reflect_prod_rev, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
end poly

variable {L : Type} [Field L] {ι : Type} [Fintype ι]

theorem exists_roots [IsAlgClosed L] (Q : L[X]) (h0 : Q.coeff 0 = 1) (hd : Q.natDegree ≤ Fintype.card ι) :
    ∃ α : ι → L, Q = ∏ i, (1 - C (α i) * X) := by
  set M := reflect (Fintype.card ι) Q with hM
  have hm : M.Monic := monic_of_natDegree_le_of_coeff_eq_one (Fintype.card ι)
    (natDegree_reflect_le.trans (max_le le_rfl hd)) (by rw [hM, coeff_reflect, revAt_le le_rfl, Nat.sub_self, h0])
  have hn : M.natDegree = Fintype.card ι := le_antisymm (natDegree_reflect_le.trans (max_le le_rfl hd))
    (le_natDegree_of_ne_zero (by rw [hM, coeff_reflect, revAt_le le_rfl, Nat.sub_self, h0]; exact one_ne_zero))
  have hs : M.Splits := IsAlgClosed.splits M
  have hc : M.roots.toList.length = Fintype.card ι := by
    rw [Multiset.length_toList, ← hn]; exact splits_iff_card_roots.1 hs
  let e : ι ≃ Fin M.roots.toList.length := (Fintype.equivFin ι).trans (finCongr hc.symm)
  refine ⟨fun i => M.roots.toList[e i], ?_⟩
  have h1 : M = ∏ i, (X - C (M.roots.toList[e i])) := by
    rw [e.prod_comp fun j => (X - C (M.roots.toList[j]))]
    conv_lhs => rw [hs.eq_prod_roots_of_monic hm, ← Multiset.coe_toList M.roots]
    rw [Multiset.map_coe, Multiset.prod_coe]
    exact (Fin.prod_univ_fun_getElem M.roots.toList fun x => X - C x).symm
  have h2 : Q = reflect (Fintype.card ι) M := by rw [hM, reflect_reflect]
  refine h2.trans ((congrArg _ h1).trans ?_)
  rw [← reflect_prod_rev, Finset.card_univ, reflect_reflect]

theorem perm_of_prod_eq {α β : ι → L} (h : ∏ i, (1 - C (α i) * X) = ∏ i, (1 - C (β i) * X)) :
    ∃ σ : Equiv.Perm ι, ∀ i, α i = β (σ i) := by
  classical
  have := congrArg (fun q => (reflect (Fintype.card ι) q).roots) h
  simp only [← Finset.card_univ, reflect_prod_rev] at this
  rw [roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => X_sub_C_ne_zero _),
    roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => X_sub_C_ne_zero _)] at this
  simp only [roots_X_sub_C, Multiset.bind_singleton] at this
  have e : ∀ x, {i // α i = x} ≃ {i // β i = x} := fun x => by
    refine Fintype.equivOfCardEq ?_
    have := congrArg (Multiset.count x) this
    simp only [Multiset.count_map] at this
    simp only [Fintype.card_subtype, eq_comm (b := x)]
    exact this
  refine ⟨Equiv.ofFiberEquiv e, fun i => ?_⟩
  exact (Equiv.ofFiberEquiv_map e i).symm

theorem natDegree_charpolyRev_le {B : Type} [CommRing B] [DecidableEq ι] (M : Matrix ι ι B) :
    M.charpolyRev.natDegree ≤ Fintype.card ι := by
  nontriviality B
  rw [← reverse_charpoly]
  exact (reverse_natDegree_le _).trans_eq (charpoly_natDegree_eq_dim M)

theorem det_pow_sub [DecidableEq ι] (M : Matrix ι ι L) (z : ι → L) (h : M.charpolyRev = ∏ i, (1 - C (z i) * X)) (i : ι) (d : ℕ) :
    (Matrix.scalar ι (z i ^ d) - M ^ d).det = 0 := by
  have hc : M.charpoly = ∏ i, (X - C (z i)) := by
    have e : reflect (Fintype.card ι) M.charpoly = M.charpolyRev := by
      rw [← reverse_charpoly, reverse, charpoly_natDegree_eq_dim]
    rw [← (reflect_reflect : reflect (Fintype.card ι) (reflect (Fintype.card ι) M.charpoly) = _), e, h]
    exact reflect_prod_rev Finset.univ z
  have h0 : M.charpoly.eval (z i) = 0 := by
    rw [hc, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [eval_charpoly] at h0
  obtain ⟨q, hq⟩ := (Matrix.scalar_commute (z i) (fun r => mul_comm _ r) M).sub_dvd_pow_sub_pow d
  rw [map_pow, hq, det_mul, h0, zero_mul]

theorem poly_pow_eq {G H n A : Type} [Group G] [Group H] [Fintype n] [DecidableEq n] [CommRing A] [IsDomain A] [CharZero A]
    (ρ : ArtinSoluble.Det G n A) (σ : ArtinSoluble.Det H n A) {g : G} {h : H} (e : ρ.poly g = σ.poly h) {m : ℕ} (hm : 0 < m) :
    ρ.poly (g ^ m) = σ.poly (h ^ m) := by
  have ht : ∀ k, ρ.trace (g ^ (k + 1)) = σ.trace (h ^ (k + 1)) := by
    intro k
    induction k using Nat.strong_induction_on with | _ k ih =>
    have h1 := ρ.newton g k
    have h2 := σ.newton h k
    rw [e] at h1
    rw [h1, neg_inj, Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, σ.coeff_zero, one_mul, one_mul,
      Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.1 hi)]] at h2
    exact add_left_cancel h2
  ext k
  induction k using Nat.strong_induction_on with | _ k ih =>
  rcases k with _ | k
  · rw [ρ.coeff_zero, σ.coeff_zero]
  refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero k) ?_
  rw [ρ.newton, σ.newton]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨j, hj⟩ : ∃ j, m * (i + 1) = j + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  rw [← pow_mul, ← pow_mul, hj, ht, ih _ (by omega)]

theorem det_natDegree_le {G n A : Type} [Group G] [Fintype n] [DecidableEq n] [CommRing A] (ρ : ArtinSoluble.Det G n A) (g : G) :
    (ρ.poly g).natDegree ≤ Fintype.card n :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk =>
    ρ.identity (fun ρ => (ρ.poly g).coeff k) (fun _ => 0) (by simp) fun r =>
      coeff_eq_zero_of_natDegree_lt (by simpa using lt_of_le_of_lt (natDegree_charpolyRev_le (r g)) hk)

theorem det_roots_ne_zero {G A : Type} [Group G] [DecidableEq ι] [CommRing A] (ρ : ArtinSoluble.Det G ι A) (g : G) (y : A →+* L)
    (β : ι → L) (h : (ρ.poly g).map y = ∏ i, (1 - C (β i) * X)) (i : ι) : β i ≠ 0 := by
  intro hi
  have h1 : ρ.det g * ρ.det g⁻¹ = 1 := by rw [← ρ.det_mul, mul_inv_cancel, ρ.det_one]
  have h2 : ((ρ.poly g).map y).coeff (Fintype.card ι) = 0 := by
    have h3 : (reflect (Fintype.card ι) ((ρ.poly g).map y)).coeff 0 = 0 := by
      rw [h, ← Finset.card_univ, reflect_prod_rev, coeff_zero_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero] at h3
    exact h3
  rw [coeff_map] at h2
  have := congrArg y h1
  simp [ArtinSoluble.Det.det, h2] at this

theorem det_roots_pow {G A : Type} [Group G] [DecidableEq ι] [CommRing A] [CharZero L] (ρ : ArtinSoluble.Det G ι A) (g : G) (y : A →+* L)
    (β : ι → L) (h : (ρ.poly g).map y = ∏ i, (1 - C (β i) * X)) {m : ℕ} (hm : 0 < m) :
    (ρ.poly (g ^ m)).map y = ∏ i, (1 - C (β i ^ m) * X) := by
  have hD : ∀ u : ι → L, (Matrix.diagonal u).charpolyRev = ∏ i, (1 - C (u i) * X) := fun u => by
    rw [charpolyRev, diagonal_map (map_zero _), ← diagonal_smul, ← diagonal_one, diagonal_sub, det_diagonal]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  let r : (ι → Lˣ) →* Matrix ι ι L :=
    (Matrix.diagonalRingHom ι L).toMonoidHom.comp (MonoidHom.compLeft (Units.coeHom L) ι)
  let u : ι → Lˣ := fun i => Units.mk0 (β i) (det_roots_ne_zero ρ g y β h i)
  have := poly_pow_eq (ρ.map y) (ArtinSoluble.Det.of r) (g := g) (h := u)
    (by rw [ArtinSoluble.Det.map_poly, h, ArtinSoluble.Det.of_poly]; exact (hD _).symm) hm
  rw [ArtinSoluble.Det.map_poly, ArtinSoluble.Det.of_poly] at this
  rw [this]
  exact hD _

end ArtinGaloisProofs.r15_3
