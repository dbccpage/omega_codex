import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.WeylDenominator
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments

open AddMonoidAlgebra Finset

variable {n : ℕ}

def symplecticRhoNormSq (n : ℕ) : ℂ := ((∑ r : Fin n, (((n : ℤ) - r) ^ 2 : ℤ) : ℤ) : ℂ)

def Sop (h : Lr n) : Lr n := D (h * SymplecticWeylDenominator) - symplecticRhoNormSq n • (h * SymplecticWeylDenominator)

lemma D_Dl' : D (SymplecticWeylDenominator : Lr n) = symplecticRhoNormSq n • SymplecticWeylDenominator := D_symplecticWeylDenominator_eq_smul

lemma B_mul_left (a b c : Lr n) : B (a * b) c = a * B b c + b * B a c := by
  rw [B_comm, B_mul_right, B_comm c b, B_comm c a]

lemma Sop_mul (h1 h2 : Lr n) : Sop (h1 * h2) = h2 * Sop h1 + h1 * Sop h2 + 2 * SymplecticWeylDenominator * B h1 h2 := by
  simp only [Sop]
  rw [mul_assoc, D_mul, D_mul h2, D_mul h1, B_mul_right, D_Dl']
  simp only [Algebra.smul_def]; ring

lemma D_variablePow_eq_sq_smul (i : Fin n) (k : ℤ) : D (xp i k) = ((k : ℂ) ^ 2) • xp i k := by
  rw [xp, D_mon]; congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp

lemma D_symmetrizedPowerSum_eq_sq_smul (m : ℤ) : D (SymmetrizedPowerSum m : Lr n) = ((m : ℂ) ^ 2) • SymmetrizedPowerSum m := by
  simp only [SymmetrizedPowerSum, D_sum, cc, D_add, D_variablePow_eq_sq_smul, Finset.smul_sum, smul_add]; push_cast; ring_nf

lemma B_smul_right (a b : Lr n) (c : ℂ) : B a (c • b) = c • B a b := by
  simp only [B, Derivation.map_smul, mul_smul_comm, Finset.smul_sum]

lemma B_symmetrizedPowerSum_symplecticWeylDenominator (m : ℕ) : (2 : Lr n) * B (SymmetrizedPowerSum m) SymplecticWeylDenominator =
    ((m : ℂ) • (∑ k ∈ range m, (SymmetrizedPowerSum k * SymmetrizedPowerSum ((m : ℤ) - k) + SymmetrizedPowerSum ((m : ℤ) - 2 * k)) - (m : ℂ) • SymmetrizedPowerSum m)) * SymplecticWeylDenominator := by
  rw [symplecticWeylDenominator_eq, B_smul_right, mul_smul_comm, radial_identity_symmetrizedPowerSum, mul_smul_comm]

theorem radial_identity_symmetrizedPowerSum₂ (m : ℕ) : Sop (SymmetrizedPowerSum m : Lr n) =
    ((m : ℂ) • ∑ k ∈ range m, (SymmetrizedPowerSum k * SymmetrizedPowerSum ((m : ℤ) - k) + SymmetrizedPowerSum ((m : ℤ) - 2 * k))) * SymplecticWeylDenominator := by
  have h := B_symmetrizedPowerSum_symplecticWeylDenominator (n := n) m
  simp only [Sop]
  rw [D_mul, D_Dl', D_symmetrizedPowerSum_eq_sq_smul]
  push_cast
  simp only [Algebra.smul_def, map_pow] at h ⊢
  linear_combination h

lemma Sop_one : Sop (1 : Lr n) = 0 := by simp [Sop, D_Dl']

end ArtinGaloisProofs.SymplecticWeylMoments
