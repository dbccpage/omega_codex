import Mathlib

set_option autoImplicit false

open Polynomial Matrix
noncomputable section
namespace ArtinGaloisProofs.InducedRepresentationReduction

variable {p : ℕ} [Fact p.Prime]

def pm (R : Type*) [CommRing R] (e t : ZMod p) : Matrix (ZMod p) (ZMod p) R :=
  fun x y => if x = t + e * y then 1 else 0

theorem affinePermMatrix_map {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (e t : ZMod p) :
    (pm R e t).map f = pm R' e t := by
  ext x y
  simp [pm, apply_ite f]

theorem affinePermMatrix_mul {R : Type*} [CommRing R] (e t e' t' : ZMod p) :
    pm R e t * pm R e' t' = pm R (e * e') (t + e * t') := by
  ext x y
  simp only [Matrix.mul_apply, pm]
  rw [Finset.sum_eq_single (t' + e' * y)]
  · simp [mul_add, add_assoc, mul_assoc]
  · intro z _ hz
    simp [hz]
  · simp

theorem pm_one {R : Type*} [CommRing R] : pm R (1 : ZMod p) 0 = 1 := by
  ext x y
  simp [pm, Matrix.one_apply]

theorem isUnit_det_pm {R : Type*} [CommRing R] (e t : ZMod p) (he : e * e = 1) :
    IsUnit (pm R e t).det := by
  have h : pm R e t * pm R e (-(e * t)) = 1 := by
    rw [affinePermMatrix_mul, he, ← pm_one]
    congr 1
    rw [mul_neg, ← mul_assoc, he]; ring
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at this
  exact IsUnit.of_mul_eq_one _ this

theorem affinePermMatrix_translation_pow {R : Type*} [CommRing R] (t : ZMod p) (m : ℕ) :
    (pm R 1 t) ^ m = pm R 1 ((m : ZMod p) * t) := by
  induction m with
  | zero => simp [pm_one]
  | succ m ih => rw [pow_succ, ih, affinePermMatrix_mul]; congr 1 <;> push_cast <;> ring

theorem charpoly_translationMatrix_zmod (t : ZMod p) : (pm (ZMod p) 1 t).charpoly = (X - 1) ^ p := by
  have h0 : (pm (ZMod p) 1 t - 1) ^ p = 0 := by
    rw [sub_pow_char_of_commute p (Commute.one_right _), affinePermMatrix_translation_pow, one_pow]
    simp [pm_one]
  have h1 := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent ⟨p, h0⟩).eq_zero
  rw [sub_eq_zero, ZMod.card, show pm (ZMod p) 1 t - 1 = pm (ZMod p) 1 t - Matrix.scalar _ (1 : ZMod p) by simp,
    Matrix.charpoly_sub_scalar] at h1
  have h2 := congrArg (fun q : (ZMod p)[X] => q.comp (X - 1)) h1
  simp only [Polynomial.comp_assoc, pow_comp, X_comp, add_comp, map_one, one_comp,
    sub_add_cancel, comp_X] at h2
  exact h2

theorem trace_inv {R : Type*} [CommRing R] (hp : p ≠ 2) (t : ZMod p) :
    (pm R (-1) t).trace = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two] at this
    exact hp this
  simp only [Matrix.trace, Matrix.diag, pm]
  rw [Finset.sum_eq_single (t / 2)]
  · rw [if_pos]; field_simp; ring
  · intro z _ hz
    rw [if_neg]
    intro h; apply hz; field_simp; linear_combination h
  · simp

theorem charpoly_reflectionMatrix (b : ℕ) (hb : p = 2 * b + 1) (hp : p ≠ 2) (t : ZMod p) :
    (pm ℤ (-1) t).charpoly = (X - 1) ^ (b + 1) * (X + 1) ^ b := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [← Matrix.charpoly_map, affinePermMatrix_map]
  set A := pm ℂ (-1 : ZMod p) t
  have hsq : A * A = 1 := by simp [A, affinePermMatrix_mul, pm_one]
  have hmem : ∀ μ ∈ A.charpoly.roots, μ = 1 ∨ μ = -1 := by
    intro μ hμ
    have h : (Matrix.scalar (ZMod p) μ - A).det = 0 := by
      have := (Polynomial.mem_roots'.1 hμ).2
      rwa [Polynomial.IsRoot.def, Matrix.eval_charpoly] at this
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have hv' : A *ᵥ v = μ • v := by
      rw [Matrix.sub_mulVec, sub_eq_zero] at hv
      rw [← hv]; ext i; simp [Matrix.mulVec_diagonal]
    have h2 : v = (μ * μ) • v := by
      calc v = (A * A) *ᵥ v := by simp [hsq]
        _ = _ := by rw [← Matrix.mulVec_mulVec, hv', Matrix.mulVec_smul, hv', smul_smul]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
    have h3 : μ * μ = 1 := by
      have := congrFun h2 i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact (mul_eq_right₀ hi).1 this.symm
    exact mul_self_eq_one_iff.1 h3
  set S := A.charpoly.roots with hS
  have hsum : S.sum = 1 := by rw [hS, ← Matrix.trace_eq_sum_roots_charpoly, trace_inv hp]
  have hcard : Multiset.card S = p := by
    rw [hS, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, ZMod.card]
  have hrep : S = Multiset.replicate (S.count 1) 1 + Multiset.replicate (S.count (-1)) (-1) := by
    have h := Multiset.filter_add_not (fun x => x = (1 : ℂ)) S
    rw [Multiset.filter_eq'] at h
    conv_lhs => rw [← h]
    congr 1
    rw [← Multiset.filter_eq']
    refine Multiset.filter_congr fun x hx => ?_
    rcases hmem x hx with rfl | rfl <;> norm_num
  have h1 := congrArg Multiset.sum hrep
  have h2 := congrArg Multiset.card hrep
  simp only [Multiset.sum_add, Multiset.sum_replicate, Multiset.card_add, Multiset.card_replicate,
    nsmul_eq_mul, mul_one, mul_neg, hsum, hcard] at h1 h2
  have h1' : S.count 1 = S.count (-1) + 1 := by
    exact_mod_cast (show ((S.count 1 : ℕ) : ℂ) = (S.count (-1) : ℕ) + 1 by linear_combination -h1)
  have ha : S.count 1 = b + 1 := by omega
  have hc : S.count (-1) = b := by omega
  rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic A)
    (by rw [hcard, Matrix.charpoly_natDegree_eq_dim, ZMod.card]), ← hS, hrep, ha, hc]
  simp
  ring

theorem charpoly_key (b : ℕ) (hb : p = 2 * b + 1) (hp : p ≠ 2) (e : ℤ) (he : e = 1 ∨ e = -1) (t : ZMod p) (i : ℕ) :
    (p : ℤ) ∣ ((pm ℤ (e : ZMod p) t).charpoly - (X - 1) ^ (b + 1) * (X - C e) ^ b).coeff i := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rcases he with rfl | rfl
  · have h : ((pm ℤ ((1 : ℤ) : ZMod p) t).charpoly - (X - 1) ^ (b + 1) * (X - C 1) ^ b).map
        (Int.castRingHom (ZMod p)) = 0 := by
      rw [Polynomial.map_sub, ← Matrix.charpoly_map, affinePermMatrix_map, Int.cast_one, charpoly_translationMatrix_zmod]
      simp [← pow_add, show b + 1 + b = p by omega]
    simpa only [Polynomial.coeff_map, coeff_zero, eq_intCast] using congrArg (fun q : (ZMod p)[X] => q.coeff i) h
  · rw [Int.cast_neg, Int.cast_one, charpoly_reflectionMatrix b hb hp]
    simp

end ArtinGaloisProofs.InducedRepresentationReduction
