import Gln.AnabelianGeometry.RiemannExistence.CharacteristicPolynomialStatements
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.FibreCardinality

noncomputable section

namespace NonPolarizableAndCovers

open Polynomial
open scoped Classical

def regularFunSubring {n : ℕ} (h : MvPolynomial (Fin n) ℂ) : Subring (NonvanishingLocus₃ h → ℂ) where
  carrier := LocalizationAwayFunctions h
  mul_mem' := by
    rintro c c' ⟨a, N, ha⟩ ⟨a', N', ha'⟩
    refine ⟨a * a', N + N', fun w => ?_⟩
    simp only [Pi.mul_apply, ha, ha', map_mul, pow_add, div_mul_div_comm]
  one_mem' := ⟨1, 0, fun w => by simp⟩
  add_mem' := by
    rintro c c' ⟨a, N, ha⟩ ⟨a', N', ha'⟩
    refine ⟨a * h ^ N' + a' * h ^ N, N + N', fun w => ?_⟩
    have hw : MvPolynomial.eval (w : Fin n → ℂ) h ≠ 0 := w.2
    simp only [Pi.add_apply, ha, ha', map_add, map_mul, map_pow]
    rw [div_add_div _ _ (pow_ne_zero _ hw) (pow_ne_zero _ hw), pow_add]
    ring
  zero_mem' := ⟨0, 0, fun w => by simp⟩
  neg_mem' := by
    rintro c ⟨a, N, ha⟩
    exact ⟨-a, N, fun w => by simp [ha, neg_div]⟩

def fibPoly {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} (p : Y → NonvanishingLocus₃ h)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) (f : Y → ℂ) (x : NonvanishingLocus₃ h) : ℂ[X] :=
  ((hfin x).toFinset.val.map (fun y => X - C (f y))).prod

section fib

variable {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} (p : Y → NonvanishingLocus₃ h)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) (f : Y → ℂ) (x : NonvanishingLocus₃ h)

theorem fibPoly_eq : fibPoly p hfin f x = ∏ y ∈ (hfin x).toFinset, (X - C (f y)) :=
  (Finset.prod_eq_multiset_prod _ _).symm

theorem fibPoly_monic : (fibPoly p hfin f x).Monic := by
  rw [fibPoly_eq]; exact monic_prod_of_monic _ _ (fun y _ => monic_X_sub_C (f y))

theorem fibPoly_natDegree : (fibPoly p hfin f x).natDegree = Nat.card (p ⁻¹' {x}) := by
  rw [fibPoly_eq, natDegree_finsetProd_X_sub_C_eq_card, Nat.card_eq_card_finite_toFinset (hfin x)]

theorem fibreDiscriminant_eq : FibreDiscriminant p hfin f x = (fibPoly p hfin f x).discr := rfl

end fib

theorem discr_eq_sign_mul_res {R : Type*} [CommRing R] {P : R[X]} (hm : P.Monic) (hd : 0 < P.degree) :
    P.discr = (-1) ^ (P.natDegree * (P.natDegree - 1) / 2) *
      P.resultant (derivative P) P.natDegree (P.natDegree - 1) := by
  rw [resultant_deriv hd, hm.leadingCoeff, mul_one, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul]

theorem fibreDiscriminant_mem_localizationAwayFunctions {n : ℕ} (h : MvPolynomial (Fin n) ℂ) {Y : Type} (p : Y → NonvanishingLocus₃ h)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) (f : Y → ℂ) (d : ℕ) (hd1 : 1 ≤ d)
    (hd : ∀ x, Nat.card (p ⁻¹' {x}) = d)
    (hc : ∀ k : ℕ, (fun w : NonvanishingLocus₃ h => (fibPoly p hfin f w).coeff k) ∈ LocalizationAwayFunctions h) :
    (fun w => FibreDiscriminant p hfin f w) ∈ LocalizationAwayFunctions h := by
  let S := regularFunSubring h
  let Q : S[X] := ∑ k ∈ Finset.range (d + 1),
    C (⟨fun w => (fibPoly p hfin f w).coeff k, hc k⟩ : S) * X ^ k
  have hmap : ∀ w : NonvanishingLocus₃ h,
      Q.map ((Pi.evalRingHom (fun _ : NonvanishingLocus₃ h => ℂ) w).comp S.subtype) = fibPoly p hfin f w := by
    intro w
    ext k
    rw [Polynomial.coeff_map]
    have hQ : Q.coeff k = if k ∈ Finset.range (d + 1) then
        (⟨fun w => (fibPoly p hfin f w).coeff k, hc k⟩ : S) else 0 := by
      simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
    rw [hQ]
    split_ifs with hk
    · rfl
    · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt]
      rw [fibPoly_natDegree, hd]
      simp only [Finset.mem_range] at hk
      omega
  let e := d * (d - 1) / 2
  let r : S := Q.resultant (derivative Q) d (d - 1)
  have key : ∀ w, FibreDiscriminant p hfin f w = (((-1 : S) ^ e * r : S) : NonvanishingLocus₃ h → ℂ) w := by
    intro w
    have hm := fibPoly_monic p hfin f w
    have hdeg : 0 < (fibPoly p hfin f w).degree := by
      rw [← natDegree_pos_iff_degree_pos, fibPoly_natDegree, hd]; omega
    rw [fibreDiscriminant_eq, discr_eq_sign_mul_res hm hdeg, fibPoly_natDegree, hd, ← hmap w, derivative_map,
      resultant_map_map]
    simp [r, e]
  have hfun : (fun w => FibreDiscriminant p hfin f w) = (((-1 : S) ^ e * r : S) : NonvanishingLocus₃ h → ℂ) := funext key
  rw [hfun]
  exact ((-1 : S) ^ e * r).property

theorem fibreDiscriminant_ne_zero {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} (p : Y → NonvanishingLocus₃ h)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) (f : Y → ℂ) (x : NonvanishingLocus₃ h) (hne : (p ⁻¹' {x}).Nonempty)
    (hinj : ∀ y y', p y = x → p y' = x → f y = f y' → y = y') : FibreDiscriminant p hfin f x ≠ 0 := by
  have hm := fibPoly_monic p hfin f x
  have hdpos : 0 < (fibPoly p hfin f x).natDegree := by
    rw [fibPoly_natDegree]; exact Nat.card_pos_iff.2 ⟨hne.to_subtype, (hfin x).to_subtype⟩
  have hsep : (fibPoly p hfin f x).Separable := by
    rw [fibPoly_eq, separable_prod_X_sub_C_iff']
    intro a ha b hb hab
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at ha hb
    exact hinj a b ha hb hab
  have hder : (derivative (fibPoly p hfin f x)).natDegree = (fibPoly p hfin f x).natDegree - 1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_derivative_le _)
    rw [coeff_derivative, Nat.sub_add_cancel hdpos, hm.coeff_natDegree, one_mul]
    exact Nat.cast_add_one_ne_zero _
  rw [fibreDiscriminant_eq, discr_eq_sign_mul_res hm (natDegree_pos_iff_degree_pos.mp hdpos)]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
  rw [← hder]
  exact resultant_ne_zero _ _ hsep

theorem exists_hasDisc (h4 : A4P) {n : ℕ} (h : MvPolynomial (Fin n) ℂ) (hh : h ≠ 0) {Y : Type}
    [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h) (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (hY : Nonempty Y) (f : Y → ℂ) (hf : f ∈ IntegralContinuousFunctions h p) : ∃ D, HasDisc p hfin f D := by
  obtain ⟨d, hd⟩ := fibreCard_const h p hp
  obtain ⟨y⟩ := hY
  have hd1 : 1 ≤ d := by
    rw [← hd (p y)]
    exact Nat.card_pos_iff.2 ⟨⟨⟨y, rfl⟩⟩, (hfin (p y)).to_subtype⟩
  have hc := (h4 h p hp hfin hh d hd f f hf hf).1
  obtain ⟨a, N, ha⟩ := fibreDiscriminant_mem_localizationAwayFunctions h p hfin f d hd1 hd hc
  exact ⟨a, N, ha⟩

end NonPolarizableAndCovers

end
