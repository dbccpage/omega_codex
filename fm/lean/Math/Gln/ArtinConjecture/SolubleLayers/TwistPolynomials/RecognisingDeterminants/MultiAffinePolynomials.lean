import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinSoluble.G.PrincipalMinorRecognition
open MvPolynomial

variable {ι R R' K : Type} [CommRing R] [CommRing R'] [Field K] {i j k : ι}

theorem exists_add_single {m : ι →₀ ℕ} (h : m i ≠ 0) : ∃ m', m = m' + Finsupp.single i 1 :=
  le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero h))

section Ring
variable {A B : MvPolynomial ι R}

theorem pderiv_pderiv_comm₂ (i j : ι) (A : MvPolynomial ι R) : pderiv i (pderiv j A) = pderiv j (pderiv i A) := by
  obtain rfl | h := eq_or_ne i j
  · rfl
  ext m
  simp [coeff_pderiv, h, h.symm, add_right_comm m (Finsupp.single i 1)]; ring

theorem coeff_of_lt {m : ι →₀ ℕ} (i) (h : degreeOf i A < m i) : coeff m A = 0 :=
  by_contra fun e => (monomial_le_degreeOf i (CompatibilityTheory.MvPolynomial.mem_support_iff.2 e)).not_gt h

theorem pderiv_eq_zero_of_degreeOf_eq_zero (h : degreeOf i A = 0) : pderiv i A = 0 := by
  ext m; change AddMonoidAlgebra.coeff (pderiv i A) m = _; rw [coeff_pderiv, show AddMonoidAlgebra.coeff A _ = 0 from coeff_of_lt i (by simp [h])]; simp

theorem pderiv_pderiv_eq_zero_of_degreeOf_le_one (h : degreeOf i A ≤ 1) : pderiv i (pderiv i A) = 0 := by
  ext m; change AddMonoidAlgebra.coeff (pderiv i (pderiv i A)) m = _; rw [coeff_pderiv, coeff_pderiv, show AddMonoidAlgebra.coeff A _ = 0 from coeff_of_lt i (h.trans_lt (by simp))]; simp

theorem degreeOf_pderiv_le (i j : ι) (A : MvPolynomial ι R) : degreeOf j (pderiv i A) ≤ degreeOf j A :=
  degreeOf_le_iff.2 fun m hm => not_lt.1 fun h => mem_support_iff.1 hm (by
    rw [coeff_pderiv, show AddMonoidAlgebra.coeff A _ = 0 from coeff_of_lt j (h.trans_le (by simp)), zero_mul])

theorem deg_det {a b c d : MvPolynomial ι R} {n : ℕ} (ha : degreeOf i a ≤ n) (hb : degreeOf i b ≤ n)
    (hc : degreeOf i c ≤ n) (hd : degreeOf i d ≤ n) : degreeOf i (a * b - c * d) ≤ n + n :=
  (degreeOf_sub_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans (add_le_add ha hb))
    ((degreeOf_mul_le _ _ _).trans (add_le_add hc hd)))

def IsMultiAffine (A : MvPolynomial ι R) : Prop := ∀ i, degreeOf i A ≤ 1

def res (A : MvPolynomial ι R) (k : ι) (B : MvPolynomial ι R) := B * pderiv k A - A * pderiv k B

def phi (A : MvPolynomial ι R) (i j : ι) := res A j (pderiv i A)

def dis (A : MvPolynomial ι R) (i j k : ι) :=
  pderiv k (phi A i j) * pderiv k (phi A i j) - 4 * phi A i j * phi (pderiv k A) i j

theorem phi_comm (A : MvPolynomial ι R) (i j) : phi A i j = phi A j i := by
  rw [phi, phi, res, res, pderiv_pderiv_comm₂, mul_comm]

theorem map_phi (f : R →+* R') (A : MvPolynomial ι R) (i j) : map f (phi A i j) = phi (map f A) i j := by
  simp only [phi, res, map_sub, map_mul, pderiv_map]

theorem map_discriminant₂ (f : R →+* R') (A : MvPolynomial ι R) (i j k) : map f (dis A i j k) = dis (map f A) i j k := by
  simp only [dis, map_sub, map_mul, ← pderiv_map, map_phi, map_ofNat]

theorem pderiv_res_eq_zero (hA : degreeOf k A ≤ 1) (hB : degreeOf k B ≤ 1) : pderiv k (res A k B) = 0 := by
  simp only [res, map_sub, pderiv_mul, pderiv_pderiv_eq_zero_of_degreeOf_le_one hA, pderiv_pderiv_eq_zero_of_degreeOf_le_one hB]; ring

theorem pderiv_four (i : ι) : pderiv i (4 : MvPolynomial ι R) = 0 := (pderiv i).map_natCast 4

namespace IsMultiAffine
variable (h : IsMultiAffine A)
include h

theorem pd (i) : IsMultiAffine (pderiv i A) := fun j => (degreeOf_pderiv_le i j A).trans (h j)

theorem dd (i) : pderiv i (pderiv i A) = 0 := pderiv_pderiv_eq_zero_of_degreeOf_le_one (h i)

theorem deg_res (hB : IsMultiAffine B) (k y) : degreeOf y (res A k B) ≤ 2 := deg_det (hB y) (h.pd k y) (h y) (hB.pd k y)

theorem deg_phi (i j y) : degreeOf y (phi A i j) ≤ 2 := h.deg_res (h.pd i) j y

theorem degreeOf_discriminant_le_four (i j k y) : degreeOf y (dis A i j k) ≤ 4 := by
  have := (degreeOf_pderiv_le k _ _).trans (h.deg_phi i j y)
  refine deg_det this this ?_ ((h.pd k).deg_phi i j y)
  rw [← map_ofNat C 4]; exact (degreeOf_C_mul_le _ _ _).trans (h.deg_phi i j y)

theorem phi_right (i j) : pderiv j (phi A i j) = 0 := pderiv_res_eq_zero (h j) (h.pd i j)

theorem phi_left (i j) : pderiv i (phi A i j) = 0 := by rw [phi_comm, h.phi_right]

theorem pderiv_pderiv_phi (i j k) : pderiv k (pderiv k (phi A i j)) = 2 * phi (pderiv k A) i j := by
  simp only [phi, res, map_sub, map_add, pderiv_mul, pderiv_pderiv_comm₂ k i, pderiv_pderiv_comm₂ k j, h.dd, map_zero]; ring

theorem pderiv_discriminant_eq_zero {y} (hy : y = i ∨ y = j ∨ y = k) : pderiv y (dis A i j k) = 0 := by
  rcases hy with rfl | rfl | rfl
  · simp [dis, pderiv_pderiv_comm₂ y k, h.phi_left, (h.pd k).phi_left, pderiv_four]
  · simp [dis, pderiv_pderiv_comm₂ y k, h.phi_right, (h.pd k).phi_right, pderiv_four]
  · simp only [dis, map_sub, pderiv_mul, h.pderiv_pderiv_phi, pderiv_four]
    simp only [phi, res, map_sub, pderiv_mul, pderiv_pderiv_comm₂ y i, pderiv_pderiv_comm₂ y j, h.dd, map_zero]; ring

end IsMultiAffine

theorem eq_C_of_deg (h : ∀ i, degreeOf i A = 0) : A = C (constantCoeff A) :=
  totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff _ _).2 fun _ hm i =>
    Nat.le_zero.1 (h i ▸ monomial_le_degreeOf i hm))

end Ring

variable {A B : MvPolynomial ι K}

theorem deg_of_dvd (h : A ∣ B) (h0 : B ≠ 0) (i) : degreeOf i A ≤ degreeOf i B := by
  obtain ⟨c, rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]; omega

theorem exists_deg (h0 : A ≠ 0) (h : ¬ IsUnit A) : ∃ i, degreeOf i A ≠ 0 := by
  by_contra! e
  rw [eq_C_of_deg e] at h0 h
  exact h ((ne_zero_of_map h0).isUnit.map C)

theorem ne_of_phi (h : phi A i j ≠ 0) : pderiv i A ≠ 0 := fun e => h (by simp [phi, res, e])

theorem IsMultiAffine.prime (h : IsMultiAffine A) (hk : degreeOf k A ≠ 0)
    (hφ : ∀ i j, i ≠ j → degreeOf i A ≠ 0 → degreeOf j A ≠ 0 → phi A i j ≠ 0) : Prime A := by
  refine Irreducible.prime ⟨fun u => hk (by simpa using deg_of_dvd (u.dvd (a := 1)) one_ne_zero k), ?_⟩
  rintro U V rfl
  obtain ⟨U0, V0⟩ : U ≠ 0 ∧ V ≠ 0 := mul_ne_zero_iff.1 fun e => hk (by simp [e])
  by_contra! n
  obtain ⟨i, hi⟩ := exists_deg U0 n.1
  obtain ⟨j, hj⟩ := exists_deg V0 n.2
  have a := h i
  have b := h j
  simp only [degreeOf_mul_eq U0 V0] at a b hφ
  refine hφ i j (by rintro rfl; omega) (by omega) (by omega) ?_
  simp only [phi, res, pderiv_mul, pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf i V = 0 by omega), pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf j U = 0 by omega),
    mul_zero, add_zero, pderiv_pderiv_comm₂ j i U, map_zero]
  ring

variable [CharZero K]

theorem deg_zero (h : pderiv i A = 0) : degreeOf i A = 0 := by
  refine Nat.le_zero.1 (degreeOf_le_iff.2 fun m hm => not_lt.1 fun l => CompatibilityTheory.MvPolynomial.mem_support_iff.1 hm ?_)
  obtain ⟨m, rfl⟩ := exists_add_single l.ne'
  simpa [CompatibilityTheory.MvPolynomial.coeff_pderiv, Nat.cast_add_one_ne_zero] using congrArg (coeff m) h

theorem deg_le_one (h : pderiv i (pderiv i A) = 0) : degreeOf i A ≤ 1 := by
  refine degreeOf_le_iff.2 fun m hm => not_lt.1 fun l => mem_support_iff.1 hm ?_
  obtain ⟨m, rfl⟩ := exists_add_single (zero_lt_one.trans l).ne'
  simpa [coeff_pderiv, Nat.cast_add_one_ne_zero] using coeff_of_lt (m := m) i ((deg_zero h).trans_lt (by simpa using l))

theorem pderiv_eq_zero_of_dvd (h : A ∣ B) (h0 : B ≠ 0) (hB : pderiv i B = 0) : pderiv i A = 0 :=
  pderiv_eq_zero_of_degreeOf_eq_zero (Nat.le_zero.1 (deg_zero hB ▸ deg_of_dvd h h0 i))

end ArtinSoluble.G.PrincipalMinorRecognition
