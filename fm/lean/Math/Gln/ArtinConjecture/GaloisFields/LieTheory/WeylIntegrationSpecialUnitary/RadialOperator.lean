import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.RadialIdentity
import Mathlib.LinearAlgebra.Vandermonde
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open AddMonoidAlgebra Equiv
noncomputable section
namespace ArtinGaloisProofs.SpecialUnitaryWeylMoments
variable {N : ℕ}

def rho (N : ℕ) : Fin N → ℤ := fun a => ((a : ℕ) : ℤ)
def QuadraticFormRho (N : ℕ) : ℤ := DifferenceQuadraticForm (rho N)

theorem Av_eq_det_vandermonde : LaurentVandermonde N = (Matrix.vandermonde (fun i : Fin N => TorusCoordinatePower i 1)).det := by
  rw [Matrix.det_vandermonde]; rfl

theorem Tp_one_pow (i : Fin N) (a : ℕ) : TorusCoordinatePower i 1 ^ a = TorusCoordinatePower i a := by
  induction a with
  | zero => simp [Tp_zero_eq_one]
  | succ a ih => rw [pow_succ, ih, Tp_mul_Tp_eq_add]; push_cast; ring_nf

theorem prod_laurentMonomial₂ {ι : Type} (s : Finset ι) (v : ι → Fin N → ℤ) : ∏ i ∈ s, mo (v i) = mo (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentMonomial_zero₅]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, laurentMonomial_mul_laurentMonomial₂]

theorem Av_eq_sum_sign_smul_mo : LaurentVandermonde N = ∑ σ : Perm (Fin N), ((σ.sign : ℤ) : ℂ) • mo (fun a => ((σ.symm a : ℕ) : ℤ)) := by
  rw [Av_eq_det_vandermonde, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.vandermonde_apply, Tp_one_pow]
  rw [show (∏ i, TorusCoordinatePower (σ i) ((i : ℕ) : ℤ)) = mo (fun a => ((σ.symm a : ℕ) : ℤ)) from ?_]
  · rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
  · simp only [TorusCoordinatePower, prod_laurentMonomial₂]; congr 1; ext a
    simp only [Finset.sum_apply, Pi.single_apply]
    rw [Finset.sum_eq_single (σ.symm a)]
    · simp
    · intro b _ hb; rw [if_neg]; intro h; exact hb (by rw [h]; simp)
    · simp

theorem Qv_perm_symm_eq_Qr (σ : Perm (Fin N)) : DifferenceQuadraticForm (fun a => ((σ.symm a : ℕ) : ℤ)) = QuadraticFormRho N := by
  simp only [QuadraticFormRho, DifferenceQuadraticForm, rho]
  rw [← Equiv.sum_comp σ]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ]; simp

theorem quadraticDiagonalOperator_laurentVandermonde : QuadraticDiagonalOperator (LaurentVandermonde N) = (QuadraticFormRho N : ℂ) • LaurentVandermonde N := by
  rw [Av_eq_sum_sign_smul_mo, Dop_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Dop_smul, quadraticDiagonalOperator_monomial, Qv_perm_symm_eq_Qr, smul_comm]

section dbl
variable {M : Type} [AddCommGroup M]

theorem tri (F : ℕ → M) (m : ℕ) : ∑ q ∈ Finset.range m, ∑ j ∈ Finset.range q, F j =
    ∑ j ∈ Finset.range m, (m - 1 - j) • F j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j => (m + 1 - 1 - j) • F j), show m + 1 - 1 - m = 0 by omega,
      zero_smul, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [show m + 1 - 1 - j = (m - 1 - j) + 1 by omega, add_smul, one_smul]

theorem dbl [Module ℂ M] (G : ℕ → M) (m : ℕ) (hG : ∀ d ≤ m, G d = G (m - d)) :
    (2 : ℂ) • ∑ q ∈ Finset.range m, ∑ p ∈ Finset.range q, G (q - p) = (m : ℂ) • ∑ a ∈ Finset.range (m - 1), G (a + 1) := by
  have h1 : ∀ q, ∑ p ∈ Finset.range q, G (q - p) = ∑ j ∈ Finset.range q, G (j + 1) := fun q => by
    rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj; congr 1; omega
  simp only [h1]; rw [tri (fun j => G (j + 1))]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ, show m - 1 + 1 - 1 - (m - 1) = 0 by omega, zero_smul,
    add_zero, show m - 1 + 1 - 1 = m - 1 by omega]
  have h2 : ∑ j ∈ Finset.range (m - 1), (m - 1 - j) • G (j + 1) = ∑ j ∈ Finset.range (m - 1), (j + 1) • G (j + 1) := by
    rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [show m - 1 - (m - 1 - 1 - j) = j + 1 by omega, show m - 1 - 1 - j + 1 = m - (j + 1) by omega,
      ← hG (j + 1) (by omega)]
  rw [two_smul, h2]; nth_rewrite 1 [← h2]
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.1 hj
  rw [← add_smul, ← Nat.cast_smul_eq_nsmul ℂ, show m - 1 - j + (j + 1) = m - 1 + 1 by omega]
end dbl

def Mop (f : LL N) : LL N := (-(2 / N : ℂ)) • (QuadraticDiagonalOperator f - (QuadraticFormRho N : ℂ) • f)

theorem smul_evT_L1_eq_powerSums (k : ℤ) : (2 : ℂ) • evT N (L1 N k) =
    (-8 * k.natAbs : ℂ) • Sk k + ((8 / N : ℂ) * (k.natAbs * (k.natAbs - 1 : ℕ) : ℕ) +
      2 * (k.natAbs : ℂ) * (-4 * N + 4 / N)) • pk k := by
  set m := k.natAbs
  have hG : ∀ q ∈ Finset.range m, ∀ p ∈ Finset.range q,
      pk (N := N) (idx k (q - p)) * pk (idx k (m - q + p)) = pk (idx k (q - p)) * pk (idx k (m - (q - p))) :=
    fun q hq p hp => by
      have := Finset.mem_range.1 hq; have := Finset.mem_range.1 hp
      rw [show m - q + p = m - (q - p) by omega]
  have hd := dbl (fun d => pk (N := N) (idx k d) * pk (idx k (m - d))) m (fun d hd => by
    beta_reduce; rw [mul_comm, show m - (m - d) = d by omega])
  have hSk : ∑ a ∈ Finset.range (m - 1), pk (N := N) (idx k (a + 1)) * pk (idx k (m - (a + 1))) = Sk k := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have := Finset.mem_range.1 ha; rw [show m - (a + 1) = m - 1 - a by omega]
  have hq : ∑ q ∈ Finset.range m, ∑ p ∈ Finset.range q, pk (N := N) k = ((∑ q ∈ Finset.range m, q : ℕ) : ℂ) • pk k := by
    simp only [Finset.sum_const, Finset.card_range, ← Finset.sum_smul, ← Nat.cast_smul_eq_nsmul ℂ]
    congr 1; rw [← Nat.cast_sum]
  have h2q : (2 : ℂ) * ((∑ q ∈ Finset.range m, q : ℕ) : ℂ) = ((m * (m - 1) : ℕ) : ℂ) := by
    rw [← Finset.sum_range_id_mul_two]; push_cast; ring
  simp only [L1, evT, map_add, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun q hq' => Finset.sum_congr rfl fun p hp => by rw [hG q hq' p hp]]
  simp only [← Finset.smul_sum, add_mul, smul_mul_assoc, one_mul]
  rw [hq, smul_add, smul_add, smul_comm (2 : ℂ) (-8 : ℂ), hd, hSk]
  have h2q' : (2 : ℂ) • (8 / (N : ℂ)) • ((∑ q ∈ Finset.range m, q : ℕ) : ℂ) • pk (N := N) k =
      ((8 / N : ℂ) * ((m * (m - 1) : ℕ) : ℂ)) • pk k := by
    rw [smul_smul, smul_smul, ← h2q]; congr 1; ring
  have hm' : (k.natAbs : ℂ) = m := rfl
  rw [h2q', hm']
  module

theorem gen_L1 (hN : (N : ℂ) ≠ 0) (k : ℤ) : LaurentVandermonde N * evT N (L1 N k) = Mop (LaurentVandermonde N * pk k) := by
  have hkm : ((k : ℤ) : ℂ) ^ 2 = (k.natAbs : ℂ) ^ 2 := by
    have h : (k : ℤ) ^ 2 = ((k.natAbs : ℕ) : ℤ) ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
    have := congrArg (fun z : ℤ => (z : ℂ)) h; simp only [Int.cast_pow, Int.cast_natCast] at this; exact this
  have e1 : (2 : ℂ) • (LaurentVandermonde N * evT N (L1 N k)) = LaurentVandermonde N * ((-8 * k.natAbs : ℂ) • Sk k +
      ((8 / N : ℂ) * (k.natAbs * (k.natAbs - 1 : ℕ) : ℕ) + 2 * (k.natAbs : ℂ) * (-4 * N + 4 / N)) • pk k) := by
    rw [← mul_smul_comm, smul_evT_L1_eq_powerSums]
  have hB : (2 : ℂ) • PolarizedDiagonalOperator (LaurentVandermonde N) (pk k) = LaurentVandermonde N * (((2 * k.natAbs * N : ℕ) : ℂ) • (((N : ℂ) - k.natAbs) • pk k + Sk k)) := by
    rw [radial, ← mul_smul_comm, radial2]
  have e2 : (2 : ℂ) • Mop (LaurentVandermonde N * pk k) = LaurentVandermonde N * ((2 * (-(2 / N : ℂ)) * ((2 * k.natAbs * N : ℕ) : ℂ)) • Sk k +
      (2 * (-(2 / N : ℂ)) * (((2 * k ^ 2 * (N - 1) : ℤ) : ℂ) + ((2 * k.natAbs * N : ℕ) : ℂ) * ((N : ℂ) - k.natAbs))) • pk k) := by
    unfold Mop
    rw [Dop_mul, quadraticDiagonalOperator_laurentVandermonde, quadraticDiagonalOperator_powerSum, hB]
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, smul_add]
    module
  have ha : (-8 * k.natAbs : ℂ) = 2 * (-(2 / N : ℂ)) * ((2 * k.natAbs * N : ℕ) : ℂ) := by push_cast; field_simp; ring
  have hb : ((8 / N : ℂ) * (k.natAbs * (k.natAbs - 1 : ℕ) : ℕ) + 2 * (k.natAbs : ℂ) * (-4 * N + 4 / N)) =
      2 * (-(2 / N : ℂ)) * (((2 * k ^ 2 * (N - 1) : ℤ) : ℂ) + ((2 * k.natAbs * N : ℕ) : ℂ) * ((N : ℂ) - k.natAbs)) := by
    rcases Nat.eq_zero_or_pos k.natAbs with h0 | hpos
    · have hk : k = 0 := by omega
      subst hk; simp
    push_cast [Nat.cast_sub (show 1 ≤ k.natAbs by omega)]
    rw [hkm]; field_simp; ring
  apply smul_right_injective (LL N) (two_ne_zero (α := ℂ))
  simp only
  rw [e1, e2, ha, hb]
end ArtinGaloisProofs.SpecialUnitaryWeylMoments
