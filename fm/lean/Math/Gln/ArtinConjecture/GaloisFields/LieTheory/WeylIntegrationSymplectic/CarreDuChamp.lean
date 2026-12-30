import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.LaurentPolynomials
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments

open AddMonoidAlgebra

variable {n : ℕ}

def xp (i : Fin n) (k : ℤ) : Lr n := mon (Pi.single i k)

lemma xp_mul_xp_eq_add (i : Fin n) (k l : ℤ) : xp i k * xp i l = xp i (k + l) := by
  rw [xp, xp, xp, mon_mul, Pi.single_add]

lemma xp_zero_eq_one (i : Fin n) : xp i 0 = 1 := by rw [xp, Pi.single_zero]; rfl

lemma eulerOperator_variablePow (j i : Fin n) (k : ℤ) : E j (xp i k) = (if j = i then (k : ℂ) else 0) • xp i k := by
  rw [xp, E_mon]; congr 1
  by_cases h : j = i
  · subst h; simp
  · rw [if_neg h, Pi.single_eq_of_ne h]; simp

def cc (i : Fin n) (k : ℤ) : Lr n := xp i k + xp i (-k)
def aa (i : Fin n) (k : ℤ) : Lr n := xp i k - xp i (-k)
def SymmetrizedVariable (i : Fin n) : Lr n := cc i 1
def av (i : Fin n) : Lr n := aa i 1
def SymmetrizedPowerSum (k : ℤ) : Lr n := ∑ i, cc i k

lemma cc_neg (i : Fin n) (k : ℤ) : cc i (-k) = cc i k := by rw [cc, cc, neg_neg, add_comm]

lemma aa_neg_eq_neg (i : Fin n) (k : ℤ) : aa i (-k) = -aa i k := by rw [aa, aa, neg_neg, neg_sub]

lemma cc_zero (i : Fin n) : cc i 0 = 2 := by rw [cc, neg_zero, xp_zero_eq_one]; norm_num

lemma antisymmetrizedPower_zero (i : Fin n) : aa i 0 = 0 := by rw [aa, neg_zero, sub_self]

lemma cc_mul (i : Fin n) (k l : ℤ) : cc i k * cc i l = cc i (k + l) + cc i (k - l) := by
  simp only [cc, add_mul, mul_add, xp_mul_xp_eq_add]
  rw [show -k + l = -(k - l) by ring, show -k + -l = -(k + l) by ring, show k + -l = k - l by ring]
  abel

lemma aa_mul_aa_eq_cc_sub_cc (i : Fin n) (k l : ℤ) : aa i k * aa i l = cc i (k + l) - cc i (k - l) := by
  simp only [aa, cc, sub_mul, mul_sub, xp_mul_xp_eq_add]
  rw [show -k + l = -(k - l) by ring, show -k + -l = -(k + l) by ring, show k + -l = k - l by ring]
  abel

lemma aa_mul_cc_eq_aa_add_aa (i : Fin n) (k l : ℤ) : aa i k * cc i l = aa i (k + l) + aa i (k - l) := by
  simp only [aa, cc, sub_mul, mul_add, xp_mul_xp_eq_add]
  rw [show -k + l = -(k - l) by ring, show -k + -l = -(k + l) by ring, show k + -l = k - l by ring]
  abel

lemma Y_cc (i : Fin n) (k : ℤ) : SymmetrizedVariable i * cc i k = cc i (k + 1) + cc i (k - 1) := by
  rw [SymmetrizedVariable, cc_mul, add_comm (1 : ℤ) k, ← cc_neg i (1 - k), neg_sub]

lemma symmetrizedVariable_mul_antisymmetrizedPower (i : Fin n) (k : ℤ) : SymmetrizedVariable i * aa i k = aa i (k + 1) + aa i (k - 1) := by
  rw [mul_comm, SymmetrizedVariable, aa_mul_cc_eq_aa_add_aa]

lemma E_cc (j i : Fin n) (k : ℤ) : E j (cc i k) = (if j = i then (k : ℂ) else 0) • aa i k := by
  rw [cc, aa, map_add, eulerOperator_variablePow, eulerOperator_variablePow, smul_sub]
  by_cases h : j = i <;> simp [h, sub_eq_add_neg, neg_smul]

lemma eulerOperator_antisymmetrizedPower (j i : Fin n) (k : ℤ) : E j (aa i k) = (if j = i then (k : ℂ) else 0) • cc i k := by
  rw [cc, aa, map_sub, eulerOperator_variablePow, eulerOperator_variablePow, smul_add]
  by_cases h : j = i <;> simp [h, sub_eq_add_neg, neg_smul]

lemma Qm_zero_eq_two_mul : (SymmetrizedPowerSum 0 : Lr n) = 2 * n := by
  simp only [SymmetrizedPowerSum, cc_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma Qm_neg_eq (k : ℤ) : (SymmetrizedPowerSum (-k) : Lr n) = SymmetrizedPowerSum k := by simp only [SymmetrizedPowerSum, cc_neg]

lemma carreDuChamp_symmetrizedPowerSum (m l : ℤ) : B (SymmetrizedPowerSum m : Lr n) (SymmetrizedPowerSum l) = ((m * l : ℤ) : ℂ) • (SymmetrizedPowerSum (m + l) - SymmetrizedPowerSum (m - l)) := by
  simp only [B, SymmetrizedPowerSum, map_sum, E_cc, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_smul_comm, aa_mul_aa_eq_cc_sub_cc]
  push_cast; rfl

end ArtinGaloisProofs.SymplecticWeylMoments
