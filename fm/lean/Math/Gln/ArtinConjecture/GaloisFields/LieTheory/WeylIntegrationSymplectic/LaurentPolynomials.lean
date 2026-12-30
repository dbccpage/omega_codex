import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments

open AddMonoidAlgebra

abbrev Lr (n : ℕ) := AddMonoidAlgebra ℂ (Fin n → ℤ)

variable {n : ℕ}

def mon (μ : Fin n → ℤ) : Lr n := single μ 1

lemma mon_mul (μ ν : Fin n → ℤ) : mon μ * mon ν = mon (μ + ν) := by
  simp [mon, single_mul_single]

lemma mon_zero : (mon 0 : Lr n) = 1 := rfl

def EulerOperatorLinearMap (k : Fin n) : ((Fin n → ℤ) →₀ ℂ) →ₗ[ℂ] ((Fin n → ℤ) →₀ ℂ) :=
  Finsupp.lsum ℂ fun μ : Fin n → ℤ => ((μ k : ℤ) : ℂ) • Finsupp.lsingle μ

def LaurentEulerOperator₂ (k : Fin n) : Lr n →ₗ[ℂ] Lr n where
  toFun a := AddMonoidAlgebra.ofCoeff (EulerOperatorLinearMap k a.coeff)
  map_add' a b := by rw [AddMonoidAlgebra.coeff_add, map_add, AddMonoidAlgebra.ofCoeff_add]
  map_smul' c a := by rw [AddMonoidAlgebra.coeff_smul, map_smul, AddMonoidAlgebra.ofCoeff_smul]; rfl

lemma Elin_single_eq_single_mul (k : Fin n) (μ : Fin n → ℤ) (c : ℂ) : LaurentEulerOperator₂ k (single μ c) = single μ ((μ k : ℂ) * c) := by
  show AddMonoidAlgebra.ofCoeff (EulerOperatorLinearMap k (Finsupp.single μ c)) = _
  rw [EulerOperatorLinearMap, Finsupp.lsum_single]
  simp only [LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul]
  rfl

lemma Elin_mul_leibniz (k : Fin n) (a b : Lr n) : LaurentEulerOperator₂ k (a * b) = a • LaurentEulerOperator₂ k b + b • LaurentEulerOperator₂ k a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp only [add_mul, map_add, ha, ha', add_smul, smul_add]; abel
  | single μ c =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add b b' hb hb' => simp only [mul_add, map_add, hb, hb', add_smul, smul_add]; abel
    | single ν d =>
      show LaurentEulerOperator₂ k (single μ c * single ν d) = single μ c * LaurentEulerOperator₂ k (single ν d) + single ν d * LaurentEulerOperator₂ k (single μ c)
      rw [single_mul_single, Elin_single_eq_single_mul, Elin_single_eq_single_mul, Elin_single_eq_single_mul, single_mul_single, single_mul_single,
        add_comm ν μ, ← single_add]
      congr 1
      simp only [Pi.add_apply, Int.cast_add]; ring

def E (k : Fin n) : Derivation ℂ (Lr n) (Lr n) := Derivation.mk' (LaurentEulerOperator₂ k) (Elin_mul_leibniz k)

lemma E_apply (k : Fin n) (a : Lr n) : E k a = LaurentEulerOperator₂ k a := rfl

lemma E_mon (k : Fin n) (μ : Fin n → ℤ) : E k (mon μ) = ((μ k : ℤ) : ℂ) • mon μ := by
  rw [E_apply, mon, Elin_single_eq_single_mul, mul_one, AddMonoidAlgebra.smul_single', mul_one]

def D (a : Lr n) : Lr n := ∑ k, E k (E k a)

def B (a b : Lr n) : Lr n := ∑ k, E k a * E k b

lemma D_mul (a b : Lr n) : D (a * b) = D a * b + a * D b + 2 * B a b := by
  simp only [D, B, Derivation.leibniz, map_add, Derivation.leibniz, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma D_add (a b : Lr n) : D (a + b) = D a + D b := by
  simp only [D, map_add, Finset.sum_add_distrib]

lemma D_smul (c : ℂ) (a : Lr n) : D (c • a) = c • D a := by
  simp only [D, Derivation.map_smul, Finset.smul_sum]

lemma D_mon (μ : Fin n → ℤ) : D (mon μ) = ((∑ k, ((μ k : ℤ) : ℂ) ^ 2)) • mon μ := by
  simp only [D, E_mon, Derivation.map_smul, smul_smul, ← Finset.sum_smul, sq]

lemma B_comm (a b : Lr n) : B a b = B b a := by
  simp only [B]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma B_mul_right (a b c : Lr n) : B a (b * c) = b * B a c + c * B a b := by
  simp only [B, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> ring

lemma B_add_right (a b c : Lr n) : B a (b + c) = B a b + B a c := by
  simp only [B, map_add, mul_add, Finset.sum_add_distrib]

end ArtinGaloisProofs.SymplecticWeylMoments
