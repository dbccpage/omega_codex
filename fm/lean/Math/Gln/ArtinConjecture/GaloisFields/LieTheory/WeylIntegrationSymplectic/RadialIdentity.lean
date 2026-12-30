import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.PairIdentity
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments

open AddMonoidAlgebra Finset

variable {n : ℕ}

def AntisymmetrizedVariableProduct : Lr n := ∏ i, av i
def SymmetrizedVandermonde : Lr n := ∏ i, ∏ j ∈ Ioi i, (SymmetrizedVariable j - SymmetrizedVariable i)

def hh (m : ℕ) (i : Fin n) : Lr n := ∑ k ∈ range m, cc i ((m : ℤ) - 2 * k)
def PP (m : ℕ) (i j : Fin n) : Lr n := ∑ k ∈ range m, (cc j k * cc i ((m : ℤ) - k) + cc i k * cc j ((m : ℤ) - k))

lemma aa_mul_Yv_eq_av_mul_hh (m : ℕ) (i : Fin n) : aa i m * SymmetrizedVariable i = av i * hh m i := by
  rw [mul_comm, symmetrizedVariable_mul_antisymmetrizedPower, hh, Finset.mul_sum]
  have e : ∀ k : ℕ, av i * cc i ((m : ℤ) - 2 * k) = aa i ((m : ℤ) - 2 * k + 1) - aa i ((m : ℤ) - 2 * (k + 1) + 1) := by
    intro k
    rw [av, aa_mul_cc_eq_aa_add_aa, show (1 : ℤ) - ((m : ℤ) - 2 * k) = -((m : ℤ) - 2 * (k + 1) + 1) by ring, aa_neg_eq_neg,
      show (1 : ℤ) + ((m : ℤ) - 2 * k) = (m : ℤ) - 2 * k + 1 by ring]
    abel
  rw [Finset.sum_congr rfl fun k _ => e k]
  have := Finset.sum_range_sub' (fun k : ℕ => aa i ((m : ℤ) - 2 * k + 1)) m
  simp only [Nat.cast_add, Nat.cast_one] at this
  rw [this]
  simp only [Nat.cast_zero, mul_zero, sub_zero]
  rw [show (m : ℤ) - 2 * m + 1 = -((m : ℤ) - 1) by ring, aa_neg_eq_neg, sub_neg_eq_add]

lemma B_one (a : Lr n) : B a 1 = 0 := by simp [B]

lemma eulerOperator_symmetrizedVariable (j i : Fin n) : E j (SymmetrizedVariable i) = (if j = i then (1 : ℂ) else 0) • av i := by
  rw [SymmetrizedVariable, E_cc]; simp [av]

lemma eulerOperator_antisymmetrizedVariable (j i : Fin n) : E j (av i) = (if j = i then (1 : ℂ) else 0) • SymmetrizedVariable i := by
  rw [av, eulerOperator_antisymmetrizedPower]; simp [SymmetrizedVariable]

lemma eulerOperator_symmetrizedPowerSum (j : Fin n) (m : ℤ) : E j (SymmetrizedPowerSum m : Lr n) = (m : ℂ) • aa j m := by
  simp only [SymmetrizedPowerSum, map_sum, E_cc, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma carreDuChamp_powerSum_antisymmetrizedVariable (m : ℕ) (i : Fin n) : B (SymmetrizedPowerSum m) (av i) = ((m : ℂ) • hh m i) * av i := by
  simp only [B, eulerOperator_symmetrizedPowerSum, eulerOperator_antisymmetrizedVariable, ite_smul, one_smul, zero_smul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [smul_mul_assoc, aa_mul_Yv_eq_av_mul_hh, smul_mul_assoc, mul_comm (av i)]
  simp

lemma carreDuChamp_powerSum_symmetrizedVariable (m : ℕ) (i : Fin n) : B (SymmetrizedPowerSum m) (SymmetrizedVariable i) = (m : ℂ) • (cc i (m + 1) - cc i ((m : ℤ) - 1)) := by
  simp only [B, eulerOperator_symmetrizedPowerSum, eulerOperator_symmetrizedVariable, ite_smul, one_smul, zero_smul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  rw [smul_mul_assoc, av, aa_mul_aa_eq_cc_sub_cc]; push_cast; rfl

lemma carreDuChamp_powerSum_symmetrizedVariable_sub (m : ℕ) (i j : Fin n) :
    (2 : Lr n) * B (SymmetrizedPowerSum m) (SymmetrizedVariable j - SymmetrizedVariable i) = ((m : ℂ) • PP m i j) * (SymmetrizedVariable j - SymmetrizedVariable i) := by
  have h := pair_id (cc j) (cc i) (SymmetrizedVariable j) (SymmetrizedVariable i) (fun k => by rw [Y_cc]) (fun k => by rw [Y_cc])
    (cc_zero j) (cc_zero i) (by rw [cc_neg]; rfl) (by rw [cc_neg]; rfl) rfl rfl m
  have e : B (SymmetrizedPowerSum m) (SymmetrizedVariable j - SymmetrizedVariable i) = B (SymmetrizedPowerSum m) (SymmetrizedVariable j) - B (SymmetrizedPowerSum m) (SymmetrizedVariable i) := by
    simp only [B, map_sub, mul_sub, Finset.sum_sub_distrib]
  rw [e, carreDuChamp_powerSum_symmetrizedVariable, carreDuChamp_powerSum_symmetrizedVariable, PP, smul_mul_assoc, mul_comm _ (SymmetrizedVariable j - SymmetrizedVariable i), h]
  rw [← smul_sub, mul_smul_comm]

lemma carreDuChamp_powerSum_antisymmetrizedVariableProduct (m : ℕ) : B (SymmetrizedPowerSum m) (AntisymmetrizedVariableProduct : Lr n) = ((m : ℂ) • ∑ i, hh m i) * AntisymmetrizedVariableProduct := by
  rw [AntisymmetrizedVariableProduct, prod_eigen (fun x => B (SymmetrizedPowerSum m) x) (fun x y => B_mul_right _ x y) (B_one _) univ av
    (fun i => (m : ℂ) • hh m i) (fun i _ => carreDuChamp_powerSum_antisymmetrizedVariable m i), Finset.smul_sum]

lemma carreDuChamp_powerSum_symmetrizedVandermonde (m : ℕ) : (2 : Lr n) * B (SymmetrizedPowerSum m) (SymmetrizedVandermonde : Lr n) = ((m : ℂ) • ∑ i, ∑ j ∈ Ioi i, PP m i j) * SymmetrizedVandermonde := by
  have hd : ∀ x y : Lr n, 2 * B (SymmetrizedPowerSum m) (x * y) = x * (2 * B (SymmetrizedPowerSum m) y) + y * (2 * B (SymmetrizedPowerSum m) x) := by
    intro x y; rw [B_mul_right]; ring
  have h1 : ∀ i : Fin n, 2 * B (SymmetrizedPowerSum m) (∏ j ∈ Ioi i, (SymmetrizedVariable j - SymmetrizedVariable i)) =
      (∑ j ∈ Ioi i, (m : ℂ) • PP m i j) * ∏ j ∈ Ioi i, (SymmetrizedVariable j - SymmetrizedVariable i) :=
    fun i => prod_eigen (fun x => 2 * B (SymmetrizedPowerSum m) x) hd (by simp [B_one]) (Ioi i) (fun j => SymmetrizedVariable j - SymmetrizedVariable i)
      (fun j => (m : ℂ) • PP m i j) (fun j _ => carreDuChamp_powerSum_symmetrizedVariable_sub m i j)
  rw [SymmetrizedVandermonde, prod_eigen (fun x => 2 * B (SymmetrizedPowerSum m) x) hd (by simp [B_one]) univ (fun i => ∏ j ∈ Ioi i, (SymmetrizedVariable j - SymmetrizedVariable i))
    (fun i => ∑ j ∈ Ioi i, (m : ℂ) • PP m i j) (fun i _ => h1 i)]
  simp only [Finset.smul_sum]

lemma sum_symmetrizedPowerSum_mul (m : ℕ) : ∑ k ∈ range m, (SymmetrizedPowerSum k * SymmetrizedPowerSum ((m : ℤ) - k) : Lr n) =
    (m : ℂ) • SymmetrizedPowerSum m + ∑ k ∈ range m, SymmetrizedPowerSum ((m : ℤ) - 2 * k) + ∑ i, ∑ j ∈ Ioi i, PP m i j := by
  have e : ∀ k : ℕ, (SymmetrizedPowerSum k * SymmetrizedPowerSum ((m : ℤ) - k) : Lr n) =
      (SymmetrizedPowerSum m + SymmetrizedPowerSum ((m : ℤ) - 2 * k)) + ∑ i, ∑ j ∈ Ioi i, (cc j k * cc i ((m : ℤ) - k) + cc i k * cc j ((m : ℤ) - k)) := by
    intro k
    have d1 : ∑ i, cc i (k : ℤ) * cc i ((m : ℤ) - k) = (SymmetrizedPowerSum m + SymmetrizedPowerSum ((m : ℤ) - 2 * k) : Lr n) := by
      simp only [SymmetrizedPowerSum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [cc_mul, show (k : ℤ) + ((m : ℤ) - k) = m by ring, show (k : ℤ) - ((m : ℤ) - k) = -((m : ℤ) - 2 * k) by ring,
        cc_neg]
    have d2 : ∑ i, ∑ j ∈ Ioi i, (cc i (k : ℤ) * cc j ((m : ℤ) - k) + cc j (k : ℤ) * cc i ((m : ℤ) - k)) =
        ∑ i, ∑ j ∈ Ioi i, (cc j k * cc i ((m : ℤ) - k) + cc i k * cc j ((m : ℤ) - k) : Lr n) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => add_comm _ _
    calc (SymmetrizedPowerSum k * SymmetrizedPowerSum ((m : ℤ) - k) : Lr n) = ∑ i, ∑ j, cc i (k : ℤ) * cc j ((m : ℤ) - k) := by
          rw [SymmetrizedPowerSum, SymmetrizedPowerSum, Finset.sum_mul_sum]
      _ = _ := sum_split _
      _ = _ := by rw [d1, d2]
  have p1 : ∑ k ∈ range m, (SymmetrizedPowerSum m : Lr n) = (m : ℂ) • SymmetrizedPowerSum m := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ]
  have p2 : ∑ k ∈ range m, ∑ i, ∑ j ∈ Ioi i, (cc j k * cc i ((m : ℤ) - k) + cc i k * cc j ((m : ℤ) - k) : Lr n) =
      ∑ i, ∑ j ∈ Ioi i, PP m i j := by
    simp only [PP]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, Finset.sum_add_distrib, p1, p2]

lemma sum_eq_sum_range_symmetrizedPowerSum (m : ℕ) : ∑ i, hh m i = (∑ k ∈ range m, SymmetrizedPowerSum ((m : ℤ) - 2 * k) : Lr n) := by
  simp only [hh, SymmetrizedPowerSum]; rw [Finset.sum_comm]

theorem radial_identity_symmetrizedPowerSum (m : ℕ) : (2 : Lr n) * B (SymmetrizedPowerSum m) (AntisymmetrizedVariableProduct * SymmetrizedVandermonde) =
    ((m : ℂ) • (∑ k ∈ range m, (SymmetrizedPowerSum k * SymmetrizedPowerSum ((m : ℤ) - k) + SymmetrizedPowerSum ((m : ℤ) - 2 * k)) - (m : ℂ) • SymmetrizedPowerSum m)) * (AntisymmetrizedVariableProduct * SymmetrizedVandermonde) := by
  calc (2 : Lr n) * B (SymmetrizedPowerSum m) (AntisymmetrizedVariableProduct * SymmetrizedVandermonde) = AntisymmetrizedVariableProduct * (2 * B (SymmetrizedPowerSum m) SymmetrizedVandermonde) + 2 * SymmetrizedVandermonde * B (SymmetrizedPowerSum m) AntisymmetrizedVariableProduct := by
        rw [B_mul_right]; ring
    _ = AntisymmetrizedVariableProduct * (((m : ℂ) • ∑ i, ∑ j ∈ Ioi i, PP m i j) * SymmetrizedVandermonde) + 2 * SymmetrizedVandermonde * (((m : ℂ) • ∑ i, hh m i) * AntisymmetrizedVariableProduct) := by
        rw [carreDuChamp_powerSum_symmetrizedVandermonde, carreDuChamp_powerSum_antisymmetrizedVariableProduct]
    _ = _ := by
        rw [Finset.sum_add_distrib, sum_symmetrizedPowerSum_mul, ← sum_eq_sum_range_symmetrizedPowerSum]
        simp only [Algebra.smul_def]; ring

end ArtinGaloisProofs.SymplecticWeylMoments
