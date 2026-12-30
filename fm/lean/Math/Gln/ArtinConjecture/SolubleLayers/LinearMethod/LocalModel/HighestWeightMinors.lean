import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentation
noncomputable section
open Matrix Finset
namespace ArtinSoluble.L.Loc.Highest
variable {N : ℕ} {R S : Type} [CommRing R] [CommRing S]

def minor (k : Fin N) (x : Matrix (Fin N) (Fin N) R) : R := (x.submatrix ((↑) : Iic k → Fin N) ((↑) : Iic k → Fin N)).det

def top (m : Fin N → ℕ) (x : Matrix (Fin N) (Fin N) R) : R := ∏ k, minor k x ^ m k

def cochar (N : ℕ) (s : R) : Matrix (Fin N) (Fin N) R := diagonal fun i => s ^ (i : ℕ)

theorem map_minor (f : R →+* S) (k : Fin N) (x) : f (minor k x) = minor k (x.map f) := by
  rw [minor, RingHom.map_det]; rfl

theorem map_top (f : R →+* S) (m : Fin N → ℕ) (x) : f (top m x) = top m (x.map f) := by
  simp [top, map_minor]

theorem minor_mul_of (k : Fin N) (x y : Matrix (Fin N) (Fin N) R) (h : ∀ i ≤ k, ∀ j ≤ k, ∀ l, k < l → x i l * y l j = 0) :
    minor k (x * y) = minor k x * minor k y := by
  rw [minor, minor, minor, ← det_mul]
  congr 1; ext i j
  simp only [submatrix_apply, mul_apply]
  rw [sum_coe_sort (Iic k) fun l => x i l * y l j]
  exact (sum_subset (subset_univ _) fun l _ hl => h _ (mem_Iic.1 i.2) _ (mem_Iic.1 j.2) l (by simpa using hl)).symm

theorem minor_upper (k : Fin N) {b : Matrix (Fin N) (Fin N) R} (hb : b.BlockTriangular id) : minor k b = ∏ i ∈ Iic k, b i i := by
  rw [minor, det_of_upperTriangular (M := b.submatrix _ _) (by exact fun i j h => hb h)]
  exact prod_coe_sort (Iic k) fun i => b i i

theorem top_upper (m : Fin N → ℕ) {b : Matrix (Fin N) (Fin N) R} (hb : b.BlockTriangular id) :
    top m b = ∏ i, b i i ^ ∑ k ∈ Ici i, m k := by
  simp only [top, minor_upper _ hb, ← prod_pow, ← prod_pow_eq_pow_sum]
  exact prod_comm' (by simp)

theorem top_mul_upper (m : Fin N → ℕ) (x) {b : Matrix (Fin N) (Fin N) R} (hb : b.BlockTriangular id) :
    top m (x * b) = top m x * top m b := by
  simp only [top, ← prod_mul_distrib, ← mul_pow]
  refine prod_congr rfl fun k _ => ?_
  rw [minor_mul_of]
  intro i _ j hj l hl
  rw [hb (show id j < id l from hj.trans_lt hl), mul_zero]

theorem top_homog (m : Fin N → ℕ) : (top m (mvPolynomialX (Fin N) (Fin N) ℤ)).IsHomogeneous (∑ i, ∑ k ∈ Ici i, m k) := by
  rw [sum_comm' (t' := univ) (s' := fun k => Iic k) (by simp)]
  refine MvPolynomial.IsHomogeneous.prod _ _ _ fun k _ => ?_
  rw [sum_const, smul_eq_mul]
  refine MvPolynomial.IsHomogeneous.pow ?_ _
  rw [minor, det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  refine (MvPolynomial.homogeneousSubmodule _ ℤ _).smul_mem (Equiv.Perm.sign σ : ℤ) ?_
  simpa using MvPolynomial.IsHomogeneous.prod (univ : Finset (Iic k)) _ _ fun i _ =>
    MvPolynomial.isHomogeneous_X ℤ ((σ i : Fin N), (i : Fin N))

theorem det_mul_expand {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (A : Matrix ι κ R) (B : Matrix κ ι R) :
    (A * B).det = ∑ φ : ι → κ, (∏ i, A i (φ i)) * (B.submatrix φ id).det := by
  have h : A * B = fun i => ∑ l, A i l • B l := by ext i j; simp [mul_apply]
  rw [h]
  refine ((detRowAlternating (n := ι) (R := R)).toMultilinearMap.map_sum fun i l => A i l • B l).trans (sum_congr rfl fun φ _ => ?_)
  exact MultilinearMap.map_smul_univ _ _ _

theorem sum_lt_of_injective (k : Fin N) {φ : Iic k → Fin N} (hφ : Function.Injective φ) {j} (hj : k < φ j) :
    ∑ i ∈ Iic k, (i : ℕ) < ∑ i, (φ i : ℕ) := by
  set I := univ.image φ
  have hI : ∑ i, (φ i : ℕ) = ∑ i ∈ I, (i : ℕ) := (sum_image fun a _ b _ h => hφ h).symm
  have hc : #(Iic k \ I) = #(I \ Iic k) := card_sdiff_comm (by rw [card_image_of_injective _ hφ, card_univ, Fintype.card_coe])
  have hpos : 0 < #(I \ Iic k) := card_pos.2 ⟨φ j, mem_sdiff.2 ⟨mem_image_of_mem _ (mem_univ _), by simpa using hj⟩⟩
  have h1 := sum_le_card_nsmul (Iic k \ I) (fun i => (i : ℕ)) k fun i hi => by simpa using (mem_sdiff.1 hi).1
  have h2 := card_nsmul_le_sum (I \ Iic k) (fun i => (i : ℕ)) (k + 1) fun i hi => by simpa using (mem_sdiff.1 hi).2
  rw [hI, ← sum_sdiff_lt_sum_sdiff]
  simp only [smul_eq_mul, hc] at h1 h2
  nlinarith

open Polynomial in
theorem minor_cochar (k : Fin N) (x g : Matrix (Fin N) (Fin N) R) (s : R) :
    ∃ q, minor k (x * cochar N s * g) = s ^ (∑ i ∈ Iic k, (i : ℕ)) * (minor k x * minor k g + s * q) := by
  have ex : ∀ d : Fin N → R, minor k (x * diagonal d * g) =
      ∑ φ : Iic k → Fin N, (∏ i, d (φ i)) * ((∏ i : Iic k, x i (φ i)) * (g.submatrix φ (↑)).det) := fun d => by
    rw [minor, submatrix_mul _ _ _ id _ Function.bijective_id, det_mul_expand]
    refine sum_congr rfl fun φ _ => ?_
    simp only [submatrix_apply, mul_diagonal, id, prod_mul_distrib, submatrix_submatrix, Function.id_comp, Function.comp_id]
    ring
  let d : Fin N → R := fun i => if i ≤ k then s ^ (i : ℕ) else 0
  have h1 : minor k (x * diagonal d * g) = s ^ (∑ i ∈ Iic k, (i : ℕ)) * (minor k x * minor k g) := by
    rw [minor_mul_of _ _ _ fun i _ j _ l hl => by simp [d, hl.not_ge],
      minor_mul_of _ _ _ fun i _ j hj l hl => by simp [(hj.trans_lt hl).ne'], minor_upper k (blockTriangular_diagonal d),
      ← prod_pow_eq_pow_sum, prod_congr rfl fun i hi => show diagonal d i i = s ^ (i : ℕ) by simp [d, mem_Iic.1 hi]]
    ring
  obtain ⟨q, hq⟩ : s ^ (∑ i ∈ Iic k, (i : ℕ) + 1) ∣ minor k (x * cochar N s * g) - minor k (x * diagonal d * g) := by
    rw [cochar, ex, ex, ← sum_sub_distrib]
    refine dvd_sum fun φ _ => ?_
    by_cases h : ∀ i, φ i ≤ k
    · simp [d, h]
    obtain ⟨j, hj⟩ := not_forall.1 h
    rw [prod_eq_zero (f := fun i => d (φ i)) (mem_univ j) (if_neg hj), zero_mul, sub_zero]
    by_cases hφ : Function.Injective φ
    · rw [prod_pow_eq_pow_sum]
      exact (pow_dvd_pow s (sum_lt_of_injective k hφ (not_le.1 hj))).mul_right _
    · obtain ⟨a, b, e, hab⟩ := Function.not_injective_iff.1 hφ
      rw [det_zero_of_row_eq hab (by ext; simp [e])]; simp
  exact ⟨q, by linear_combination hq + h1⟩

open Polynomial in
theorem top_cochar (m : Fin N → ℕ) : ∃ e, ∀ x g : Matrix (Fin N) (Fin N) R, ∃ q : R[X],
    (∀ s, q.eval s = top m (x * cochar N s * g)) ∧ q.coeff e = top m x * top m g := by
  refine ⟨∑ k : Fin N, (∑ i ∈ Iic k, (i : ℕ)) * m k, fun x g => ⟨top m (x.map C * cochar N X * g.map C), fun s => ?_, ?_⟩⟩
  · rw [← coe_evalRingHom, map_top]
    congr 1; ext i j
    simp [mul_apply (N := g), mul_apply (N := g.map C), cochar, eval_finset_sum]
    exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
  · choose q hq using fun k => minor_cochar k (x.map C) (g.map C) X
    simp only [top, hq, mul_pow, prod_mul_distrib, ← pow_mul, prod_pow_eq_pow_sum, coeff_X_pow_mul', le_rfl, if_true, Nat.sub_self]
    simp [coeff_zero_eq_eval_zero, eval_prod, ← map_minor, mul_pow, prod_mul_distrib]

end ArtinSoluble.L.Loc.Highest
